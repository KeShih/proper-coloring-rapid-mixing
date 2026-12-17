import Thermal.Evolution
/-! A forward warm-start invariant. The weight of edges between still
unvisited vertices is the only part of the initial density that remains. -/
open Finset Potts Function
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B : ℝ} {q : ℕ} {s : Finset V} {x y : V → ℕ} {i : V}

def Warm (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (q : ℕ)
    (x : V → ℕ) (s : Finset V) (f : (V → ℕ) → ℝ) :=
  (∀ y ∈ space V q, f y ≠ 0 → ∀ j ∈ s, y j = x j) ∧
  (∀ y ∈ space V q, f y * (law (inside G s) hB).w x *
    spare G q B ^ (Fintype.card V - s.card) ≤ Z (law G hB) (space V q))

lemma initial_warm (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B)
    (x : V → ℕ) (q : ℕ) : Warm G hB q x univ (initial (law G hB) q x) := by
  have he : inside G univ = G := by
    ext i j
    change (G.Adj i j ∧ i ∈ (univ : Finset V) ∧ j ∈ (univ : Finset V)) ↔ _
    simp
  refine ⟨fun y _ hf j _ => ?_,fun y _ => ?_⟩
  · by_cases h : x = y
    · rw [h]
    · exact False.elim (hf (if_neg h))
  · simp only [initial,he,card_univ,tsub_self,pow_zero,mul_one]
    split
    · subst x
      rw [div_mul_cancel₀ _ ((law G hB).pos y).ne']
    · rw [zero_mul]
      exact Z_nn _ _

lemma warm_score (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B)
    (h1 : B ≤ 1) (hx : x ∈ space V q) (hy0 : y ∈ space V q) (hi : i ∈ s)
    (hy : ∀ j ∈ s.erase i, y j = x j) :
    score B (G.neighborFinset i) y (x i) * (law (inside G (s.erase i)) hB).w x ≤
      (law (inside G s) hB).w x := by
  have he : inside (inside G s) {i}ᶜ = inside G (s.erase i) := by
    ext j k
    change ((G.Adj j k ∧ j ∈ s ∧ k ∈ s) ∧ j ∈ ({i}ᶜ : Finset V) ∧ k ∈ ({i}ᶜ : Finset V)) ↔
      (G.Adj j k ∧ j ∈ s.erase i ∧ k ∈ s.erase i)
    simp only [mem_erase, mem_compl, mem_singleton]
    tauto
  have hn : (inside G s).neighborFinset i = s.filter (G.Adj i) := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    change (G.Adj i j ∧ i ∈ s ∧ j ∈ s) ↔ _
    simp [hi,and_comm]
  have ha : score B (s.filter (G.Adj i)) y (x i) = score B (s.filter (G.Adj i)) x (x i) :=
    prod_congr rfl fun j hj => by
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      rw [hy j (mem_erase.mpr ⟨h.ne.symm,hj⟩)]
  have hy' : y ∈ pin q s y := own hy0 s
  have he' : mono (inside (inside G s) {i}ᶜ) x = mono (inside G (s.erase i)) x := by
    ext e
    induction e using Sym2.ind with
    | h j k => rw [Counting.mem_mono_mk,Counting.mem_mono_mk,he]
  rw [factor_single (inside G s) hB (own hx {i}), he', hn,
    score_split G B (x i) hi hy', ha, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (score_pos hB _ _ _).le (boundary_bound G hB h1 _ _ _ _).2)
    (pow_pos hB _).le

variable {hB : 0 < B} {f : (V → ℕ) → ℝ}

lemma warm_support (hw : Warm G hB q x s f) (i : V) (hy : y ∈ space V q)
    (hf : P (law G hB) q i f y ≠ 0) : ∀ j ∈ s.erase i, y j = x j := by
  intro j hj
  obtain ⟨hji,hjs⟩ := mem_erase.mp hj
  by_contra h
  apply hf
  refine (E_congr (law G hB) (pin q {i} y) (g := fun _ => 0) fun z hz => ?_).trans
    (E_const _ _ (pin_ne hy _) _)
  by_contra hz'
  have hjz := (mem_filter.mp hz).2 j (by simpa using hji)
  exact h (hjz.symm.trans (hw.1 z (mem_filter.mp hz).1 hz' j hjs))

lemma warm_old (hw : Warm G hB q x s f) (hi : i ∉ s) (hy : y ∈ space V q) :
    P (law G hB) q i f y * (law (inside G (s.erase i)) hB).w x *
      spare G q B ^ (Fintype.card V - (s.erase i).card) ≤ Z (law G hB) (space V q) := by
  rw [erase_eq_of_notMem hi,P,← E_mul,← E_mul]
  exact (E_mono _ _ (g := fun _ => Z (law G hB) (space V q)) fun z hz =>
    hw.2 z (mem_filter.mp hz).1).trans_eq (E_const _ _ (pin_ne hy _) _)

lemma warm_new (h1 : B ≤ 1) (hs : 0 < spare G q B)
    (hx : x ∈ space V q) (hw : Warm G hB q x s f) (hf : density (law G hB) q f)
    (hi : i ∈ s) (hy : y ∈ space V q) :
    P (law G hB) q i f y * (law (inside G (s.erase i)) hB).w x *
      spare G q B ^ (Fintype.card V - (s.erase i).card) ≤ Z (law G hB) (space V q) := by
  by_cases hp : P (law G hB) q i f y = 0
  · rw [hp,zero_mul,zero_mul]
    exact Z_nn _ _
  have hy' := warm_support hw i hy hp
  have hu (a : ℕ) (ha : a ∈ range q) : update y i a ∈ space V q :=
    (mem_filter.mp (change_mem (mem_singleton_self i) (own hy _) ha)).1
  have he : P (law G hB) q i f y =
      score B (G.neighborFinset i) y (x i) * f (update y i (x i)) / norm G q B y i := by
    rw [avg_eq G hB hy, sum_eq_single_of_mem (x i) (in_space.mp hx i)]
    intro a ha hne
    have hz : f (update y i a) = 0 := by
      by_contra h
      exact hne (by simpa only [update_self] using hw.1 _ (hu a ha) h i hi)
    rw [hz, mul_zero]
  have hk : Fintype.card V - (s.erase i).card = Fintype.card V - s.card + 1 := by
    have := card_erase_add_one hi
    have := card_le_univ s
    omega
  have hm := norm_ge (G := G) (q := q) hB h1 y i
  have hn := hs.trans_le hm
  have hc := hu (x i) (in_space.mp hx i)
  have ha := mul_le_mul_of_nonneg_left (warm_score G hB h1 hx hy hi hy') (hf.1 _ hc)
  rw [he,hk,pow_succ]
  calc
    _ = f (update y i (x i)) * (score B (G.neighborFinset i) y (x i) *
        (law (inside G (s.erase i)) hB).w x) * spare G q B ^ (Fintype.card V - s.card) *
        (spare G q B / norm G q B y i) := by ring
    _ ≤ _ := by
      apply le_trans (mul_le_of_le_one_right _ ((div_le_one hn).mpr hm))
      · exact (mul_le_mul_of_nonneg_right ha (pow_pos hs _).le).trans (hw.2 _ hc)
      · exact mul_nonneg (mul_nonneg (hf.1 _ hc)
          (mul_nonneg (score_pos hB _ _ _).le ((law _ hB).pos _).le)) (pow_pos hs _).le

lemma warm_update (h1 : B ≤ 1) (hs : 0 < spare G q B)
    (hx : x ∈ space V q) (hw : Warm G hB q x s f) (hf : density (law G hB) q f) (i : V) :
    Warm G hB q x (s.erase i) (P (law G hB) q i f) :=
  ⟨fun _ hy => warm_support hw i hy, fun _ hy =>
    if hi : i ∈ s then warm_new h1 hs hx hw hf hi hy else warm_old hw hi hy⟩

end Thermal
