import Optimal.Field.Defs2
import Endpoint.Diagonal

/-! # Pinned colorings as a weighted list instance

We keep the original vertex type. A pinned vertex is isolated with its color
fixed by a singleton list. Its old neighbors lose that color from their lists.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

noncomputable section
namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}

private def pinGraph (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ s ∧ j ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    DecidableRel (pinGraph G s).Adj :=
  inferInstanceAs (DecidableRel fun i j => G.Adj i j ∧ i ∈ s ∧ j ∈ s)

private def pinLists (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (s : Finset V) (σ : V → ℕ) (i : V) : Finset ℕ :=
  if i ∈ s then residual G (unifList q) s σ i else {σ i}

private lemma pinLists_subset (hσ : σ ∈ Ω G (unifList q)) (s : Finset V) (i : V) :
    pinLists G q s σ i ⊆ range q := by
  intro a ha
  unfold pinLists at ha
  split_ifs at ha
  · exact (mem_sdiff.mp ha).1
  · rw [mem_singleton.mp ha]
    exact ((mem_Ω_iff _ _ _).mp hσ).1 i

private lemma pinGraph_space (hσ : σ ∈ Ω G (unifList q)) (s : Finset V) :
    Ω (pinGraph G s) (pinLists G q s σ) = pinned G (unifList q) s σ := by
  ext x
  rw [mem_Ω_iff, pinned, mem_filter, mem_Ω_iff]
  constructor
  · rintro ⟨hlist, hproper⟩
    have hf (i) (hi : i ∉ s) : x i = σ i := by
      simpa [pinLists, hi] using hlist i
    have he (i j) (hij : G.Adj i j) (hi : i ∈ s) (hj : j ∉ s) : x i ≠ x j := by
      have h := hlist i
      rw [pinLists, if_pos hi] at h
      intro heq
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,
        mem_sdiff.mpr ⟨(G.mem_neighborFinset i j).mpr hij, hj⟩, (hf j hj).symm.trans heq.symm⟩)
    refine ⟨⟨fun i => pinLists_subset hσ s i (hlist i), fun i j hij => ?_⟩, hf⟩
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact hproper i j ⟨hij, hi, hj⟩
    · exact he i j hij hi hj
    · exact (he j i hij.symm hj hi).symm
    · rw [hf i hi, hf j hj]
      exact ((mem_Ω_iff _ _ _).mp hσ).2 i j hij
  · rintro ⟨hx, hf⟩
    refine ⟨fun i => ?_, fun i j hij => hx.2 i j hij.1⟩
    unfold pinLists
    split_ifs with hi
    · exact mem_residual (G := G) (L := unifList q) (s := s) (σ := σ)
        (mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr hx, hf⟩) i
    · exact mem_singleton.mpr (hf i hi)

private lemma pinGraph_degree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (i : V) : (pinGraph G s).degree i = if i ∈ s then liveDeg G s i else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hadj (j) : (pinGraph G s).Adj i j ↔ G.Adj i j ∧ i ∈ s ∧ j ∈ s := Iff.rfl
  split_ifs with hi
  · have h : (pinGraph G s).neighborFinset i = s.filter (G.Adj i) := by
      ext j
      simp [hadj, hi, and_comm]
    rw [h, liveDeg]
  · have h : (pinGraph G s).neighborFinset i = ∅ := by
      ext j
      simp [hadj, hi]
    rw [h, card_empty]

private lemma pinLists_card (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ : V → ℕ) (i : V) (hi : i ∈ s) :
    (q : ℝ) - G.maxDegree + liveDeg G s i ≤ (pinLists G q s σ i).card := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  have hc := card_sdiff_add_card_inter (G.neighborFinset i) s
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have him : ((G.neighborFinset i \ s).image σ).card ≤ (G.neighborFinset i \ s).card :=
    card_image_le
  have hb := le_card_sdiff ((G.neighborFinset i \ s).image σ) (range q)
  rw [card_range] at hb
  have hd := G.degree_le_maxDegree i
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, pinLists, if_pos hi, Endpoint.Pinning.residual, unifList, liveDeg]
  exact_mod_cast (show q + (s.filter (G.Adj i)).card ≤
    ((range q) \ ((G.neighborFinset i \ s).image σ)).card + G.maxDegree by omega)

private lemma rate_mass_le {d b a r m : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (ha : 0 < a)
    (hr : r ≤ 1 - (d / b) / a) (hm : b * a ≤ m) : r * m ≤ m - d := by
  rw [div_div] at hr
  have hr' : d / (b * a) ≤ 1 - r := by linarith
  have hr0 : 0 ≤ 1 - r := (div_nonneg hd (mul_pos hb ha).le).trans hr'
  have hd' : d ≤ (1 - r) * m :=
    ((div_le_iff₀ (mul_pos hb ha)).mp hr').trans (mul_le_mul_of_nonneg_left hm hr0)
  linarith

/-- Restrict the weighted list estimate to a pinned ordinary coloring space.
Only values of the tilt occurring on the fiber need satisfy the field bounds. -/
theorem tiltSI_pinned_of_lists (H : Field.ListFieldSI) {α ρ : V → ℝ}
    (hq : G.maxDegree + 2 ≤ q) (hσ : σ ∈ Ω G (unifList q))
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1)
    (hr : ∀ i ∈ s, 0 < ρ i ∧
      ρ i ≤ 1 - ((liveDeg G s i : ℝ) / (((q : ℝ) - G.maxDegree) + liveDeg G s i)) / α i) :
    TiltSI (pinned G (unifList q) s σ) s α ρ := by
  intro w hw u
  let h := fun i a => if i ∈ s then max (α i) (min (w i a) 1) else 1
  let v := fun i a => if i ∈ s then u i a else 0
  let r := fun i => if i ∈ s then ρ i else 1
  have hh (i) (a) : 0 < h i a ∧ h i a ≤ 1 := by
    unfold h
    split_ifs with hi
    · exact ⟨(ha i hi).1.trans_le (le_max_left _ _),
        max_le (ha i hi).2 (min_le_right _ _)⟩
    · exact ⟨one_pos, le_rfl⟩
  have hr' (i : V) : 0 < r i ∧ r i * (∑ a ∈ pinLists G q s σ i, h i a) ≤
      (∑ a ∈ pinLists G q s σ i, h i a) - (pinGraph G s).degree i := by
    rw [pinGraph_degree]
    by_cases hi : i ∈ s
    · rw [if_pos hi, show r i = ρ i by simp [r, hi]]
      have hq' : 0 < (q : ℝ) - G.maxDegree := sub_pos.mpr
        (by exact_mod_cast (show G.maxDegree < q by omega))
      refine ⟨(hr i hi).1, rate_mass_le (Nat.cast_nonneg _) (by positivity)
        (ha i hi).1 (hr i hi).2 ?_⟩
      calc
        _ ≤ ((pinLists G q s σ i).card : ℝ) * α i :=
          mul_le_mul_of_nonneg_right (pinLists_card G q σ i hi) (ha i hi).1.le
        _ = ∑ _a ∈ pinLists G q s σ i, α i := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun a _ => by
          unfold h
          rw [if_pos hi]
          exact le_max_left _ _
    · simp [r, hi]
  have hne : (Ω (pinGraph G s) (pinLists G q s σ)).Nonempty :=
    (pinGraph_space hσ s).symm ▸ pinned_nonempty hσ s
  have hsi := H (h := h) (u := v) (ρ := r) (pinLists_subset hσ s) hne
    (fun i a _ => hh i a) hr'
  have hg (x : V → ℕ) : (∑ i, v i (x i)) = ∑ i ∈ s, u i (x i) := by
    simp only [v, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hu (x : V → ℕ) : (∑ i, (v i (x i)) ^ 2 / r i) =
      ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i := by
    rw [← sum_subset (subset_univ s) (f := fun i => (v i (x i)) ^ 2 / r i)
      (fun i _ hi => by simp [v, hi])]
    exact sum_congr rfl fun i hi => by simp [v, r, hi]
  have hW (x) (hx : x ∈ pinned G (unifList q) s σ) : wt univ h x = wt s w x := by
    unfold wt
    rw [← prod_subset (subset_univ s) (f := fun i => h i (x i)) (fun i _ hi => by simp [h, hi])]
    exact prod_congr rfl fun i hi => by
      simp only [h, if_pos hi, min_eq_left (hw i hi x hx).2, max_eq_right (hw i hi x hx).1]
  dsimp only at hsi ⊢
  rw [pinGraph_space hσ s] at hsi
  simp_rw [hg, hu] at hsi
  have hsum (F : (V → ℕ) → ℝ) :
      ∑ x ∈ pinned G (unifList q) s σ, wt univ h x * F x =
      ∑ x ∈ pinned G (unifList q) s σ, wt s w x * F x :=
    sum_congr rfl fun x hx => by rw [hW x hx]
  rw [sum_congr rfl hW, hsum, hsum, hsum] at hsi
  exact hsi

end Optimal
