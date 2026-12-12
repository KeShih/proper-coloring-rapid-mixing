import Endpoint.External.MeetingWalk
import Endpoint.External.DonorDefs

/-! # Replacing the islands by their donors, `route:donate`

The islands `Y 0, …, Y (m-1)` are replaced in order by `(a c_i)(b d_i) z|_{Y_i}`,
starting from `z₁`, the colouring after the compressions (`z`) and the moves of
the last neighbours `H₁`. Every intermediate colouring is proper, given:

* test 2 at `z` for every island,
* the new colours on `H₁` avoid the pair and all donors,
* donor positions see users of the pair (in `z₁`) only inside earlier islands
  (test 3 together with the moves of `H₁` and of the singletons),
* the two forbidden events between islands.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor

namespace Endpoint.External.Route

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {L : W → Finset ℕ} {m : ℕ}

/-- The colouring after replacing the islands with index below `k`. -/
noncomputable def donate (Y : Fin m → Finset W) (a b : ℕ) (pair : Fin m → ℕ × ℕ)
    (z₁ : W → ℕ) (k : ℕ) : W → ℕ :=
  fun v => if h : ∃ i : Fin m, (i : ℕ) < k ∧ v ∈ Y i then
    donorSwap a b (pair (Classical.choose h)) (z₁ v) else z₁ v

/-- Hypotheses of the replacement phase. -/
structure DonateHyp (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset ℕ) (a b : ℕ)
    (Y : Fin m → Finset W) (pair : Fin m → ℕ × ℕ) (z z₁ : W → ℕ) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  ne : a ≠ b
  distinct : ∀ i, (pair i).1 ≠ (pair i).2 ∧ (pair i).1 ≠ a ∧ (pair i).1 ≠ b ∧
    (pair i).2 ≠ a ∧ (pair i).2 ≠ b
  proper : z₁ ∈ Ω G L
  same : ∀ i, ∀ v ∈ Y i, z₁ v = z v
  lists : ∀ i, ∀ v ∈ Y i, donorSwap a b (pair i) (z v) ∈ L v
  moved : ∀ w, z₁ w ≠ z w → z₁ w ≠ a ∧ z₁ w ≠ b ∧ ∀ i, z₁ w ≠ (pair i).1 ∧ z₁ w ≠ (pair i).2
  test2 : ∀ i, Test2 G (Y i) z a b (pair i)
  test3 : ∀ i, ∀ u ∈ Y i, (z u = (pair i).1 ∨ z u = (pair i).2) → ∀ w, w ∉ Y i → G.Adj u w →
    (z₁ w = a ∨ z₁ w = b) → ∃ j, j < i ∧ w ∈ Y j
  event1 : ∀ i j, i ≠ j → ∀ u ∈ Y i, ∀ w ∈ Y j, G.Adj u w → (z u = a ∨ z u = b) →
    (z w = a ∨ z w = b) → designated a (pair i) (z u) ≠ designated a (pair j) (z w)
  event2 : ∀ i j, i ≠ j → ∀ u ∈ Y i, ∀ w ∈ Y j, G.Adj u w →
    ¬ ((z u = (pair i).1 ∨ z u = (pair i).2) ∧ (z w = (pair j).1 ∨ z w = (pair j).2))


section Swap

private lemma dsw_inv {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b)
    (hd : e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b) (c : ℕ) :
    donorSwap a b e (donorSwap a b e c) = c := by
  obtain ⟨x, y⟩ := e
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only at h1 h2 h3 h4 h5
  simp only [donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma dsw_inj {a b : ℕ} {e : ℕ × ℕ} {c c' : ℕ}
    (h : donorSwap a b e c = donorSwap a b e c') : c = c' := by
  unfold donorSwap at h
  exact (Equiv.swap b e.2).injective ((Equiv.swap a e.1).injective h)

private lemma dsw_user {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b)
    (hd : e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b) {c : ℕ} (hc : c = a ∨ c = b) :
    donorSwap a b e c = designated a e c := by
  obtain ⟨x, y⟩ := e
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only at h1 h2 h3 h4 h5
  simp only [donorSwap, designated, Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma dsw_pair_iff {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b)
    (hd : e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b) {c : ℕ} :
    (donorSwap a b e c = a ∨ donorSwap a b e c = b) ↔ (c = e.1 ∨ c = e.2) := by
  obtain ⟨x, y⟩ := e
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only at h1 h2 h3 h4 h5 ⊢
  simp only [donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma dsw_fix {a b : ℕ} {e : ℕ × ℕ} {c : ℕ} (h1 : ¬ (c = a ∨ c = b))
    (h2 : ¬ (c = e.1 ∨ c = e.2)) : donorSwap a b e c = c := by
  obtain ⟨x, y⟩ := e
  simp only at h2
  simp only [donorSwap, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- A user of the pair is not sent into the pair. -/
private lemma dsw_user_out {a b : ℕ} {e : ℕ × ℕ} (hab : a ≠ b)
    (hd : e.1 ≠ e.2 ∧ e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b) {c : ℕ} (hc : c = a ∨ c = b) :
    ¬ (donorSwap a b e c = a ∨ donorSwap a b e c = b) := by
  rw [dsw_pair_iff hab hd]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  omega

end Swap

omit [Fintype W] in
theorem donate_zero (Y : Fin m → Finset W) (a b : ℕ) (pair : Fin m → ℕ × ℕ) (z₁ : W → ℕ) :
    donate Y a b pair z₁ 0 = z₁ := by
  funext v
  simp [donate]

omit [Fintype W] in
theorem donate_of_mem {Y : Fin m → Finset W} (hdisj : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (a b : ℕ) (pair : Fin m → ℕ × ℕ) (z₁ : W → ℕ) {k : ℕ} {i : Fin m} (hi : (i : ℕ) < k)
    {v : W} (hv : v ∈ Y i) : donate Y a b pair z₁ k v = donorSwap a b (pair i) (z₁ v) := by
  have h : ∃ j : Fin m, (j : ℕ) < k ∧ v ∈ Y j := ⟨i, hi, hv⟩
  unfold donate
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have hc : Classical.choose h = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) hs.2 hv
  rw [hc]

omit [Fintype W] in
theorem donate_of_not_mem (Y : Fin m → Finset W) (a b : ℕ) (pair : Fin m → ℕ × ℕ)
    (z₁ : W → ℕ) {k : ℕ} {v : W} (hv : ∀ i : Fin m, (i : ℕ) < k → v ∉ Y i) :
    donate Y a b pair z₁ k v = z₁ v := by
  unfold donate
  rw [dif_neg]
  rintro ⟨i, hi, hvi⟩
  exact hv i hi hvi

/-- A replaced site next to an unreplaced site (route.tex, the replacement step). -/
private lemma cross_ne {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ}
    {z z₁ : W → ℕ} (h : DonateHyp G L a b Y pair z z₁) {k : ℕ} {i : Fin m}
    (hik : (i : ℕ) < k) {u w : W} (hu : u ∈ Y i) (hw : ∀ j : Fin m, (j : ℕ) < k → w ∉ Y j)
    (hadj : G.Adj u w) : donorSwap a b (pair i) (z u) ≠ z₁ w := by
  have hp := (mem_Ω_iff G L z₁).mp h.proper
  have hwi : w ∉ Y i := hw i hik
  have hd := h.distinct i
  by_cases hua : z u = a ∨ z u = b
  · rw [dsw_user h.ne hd hua]
    have t2 := h.test2 i u hu hua w hwi hadj
    by_cases hm : z₁ w = z w
    · rw [hm]
      exact fun e => t2 e.symm
    · have mv := (h.moved w hm).2.2 i
      intro e
      unfold designated at e
      split_ifs at e
      · exact mv.1 e.symm
      · exact mv.2 e.symm
  · by_cases huc : z u = (pair i).1 ∨ z u = (pair i).2
    · intro e
      have hab : z₁ w = a ∨ z₁ w = b := by
        rw [← e]
        exact (dsw_pair_iff h.ne hd).mpr huc
      obtain ⟨j, hj, hwj⟩ := h.test3 i u hu huc w hwi hadj hab
      exact hw j (lt_trans (Fin.lt_def.mp hj) hik) hwj
    · rw [dsw_fix hua huc, ← h.same i u hu]
      exact hp.2 u w hadj

/-- Two replaced sites across an edge (route.tex, the replacement step). -/
private lemma both_ne {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ}
    {z z₁ : W → ℕ} (h : DonateHyp G L a b Y pair z z₁) {i j : Fin m} {u w : W}
    (hu : u ∈ Y i) (hw : w ∈ Y j) (hadj : G.Adj u w) :
    donorSwap a b (pair i) (z u) ≠ donorSwap a b (pair j) (z w) := by
  have hp := (mem_Ω_iff G L z₁).mp h.proper
  have hzuw : z u ≠ z w := by
    rw [← h.same i u hu, ← h.same j w hw]
    exact hp.2 u w hadj
  by_cases hij : i = j
  · subst hij
    exact fun e => hzuw (dsw_inj e)
  have hwi : w ∉ Y i := fun hwi => Finset.disjoint_left.mp (h.disjoint i j hij) hwi hw
  have huj : u ∉ Y j := fun huj => Finset.disjoint_left.mp (h.disjoint i j hij) hu huj
  have hdi := h.distinct i
  have hdj := h.distinct j
  have e1 := h.event1 i j hij u hu w hw hadj
  have e2 := h.event2 i j hij u hu w hw hadj
  by_cases hua : z u = a ∨ z u = b
  · by_cases hwa : z w = a ∨ z w = b
    · rw [dsw_user h.ne hdi hua, dsw_user h.ne hdj hwa]
      exact e1 hua hwa
    · by_cases hwc : z w = (pair j).1 ∨ z w = (pair j).2
      · intro e
        apply dsw_user_out h.ne hdi hua
        rw [e]
        exact (dsw_pair_iff h.ne hdj).mpr hwc
      · rw [dsw_fix hwa hwc, dsw_user h.ne hdi hua]
        exact fun e => h.test2 i u hu hua w hwi hadj e.symm
  · by_cases hwa : z w = a ∨ z w = b
    · by_cases huc : z u = (pair i).1 ∨ z u = (pair i).2
      · intro e
        apply dsw_user_out h.ne hdj hwa
        rw [← e]
        exact (dsw_pair_iff h.ne hdi).mpr huc
      · rw [dsw_fix hua huc, dsw_user h.ne hdj hwa]
        exact h.test2 j w hw hwa u huj hadj.symm
    · by_cases huc : z u = (pair i).1 ∨ z u = (pair i).2
      · by_cases hwc : z w = (pair j).1 ∨ z w = (pair j).2
        · exact absurd ⟨huc, hwc⟩ e2
        · rw [dsw_fix hwa hwc]
          intro e
          apply hwa
          rw [← e]
          exact (dsw_pair_iff h.ne hdi).mpr huc
      · rw [dsw_fix hua huc]
        by_cases hwc : z w = (pair j).1 ∨ z w = (pair j).2
        · intro e
          apply hua
          rw [e]
          exact (dsw_pair_iff h.ne hdj).mpr hwc
        · rw [dsw_fix hwa hwc]
          exact hzuw

/-- Every intermediate colouring of the replacement phase is proper. -/
theorem donate_mem {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ} {z z₁ : W → ℕ}
    (h : DonateHyp G L a b Y pair z z₁) (k : ℕ) : donate Y a b pair z₁ k ∈ Ω G L := by
  have hp := (mem_Ω_iff G L z₁).mp h.proper
  rw [mem_Ω_iff]
  constructor
  · intro v
    by_cases hv : ∃ i : Fin m, (i : ℕ) < k ∧ v ∈ Y i
    · obtain ⟨i, hi, hvi⟩ := hv
      rw [donate_of_mem h.disjoint a b pair z₁ hi hvi, h.same i v hvi]
      exact h.lists i v hvi
    · push Not at hv
      rw [donate_of_not_mem Y a b pair z₁ hv]
      exact hp.1 v
  · intro u w hadj
    by_cases hu : ∃ i : Fin m, (i : ℕ) < k ∧ u ∈ Y i
    · obtain ⟨i, hi, hui⟩ := hu
      rw [donate_of_mem h.disjoint a b pair z₁ hi hui, h.same i u hui]
      by_cases hw : ∃ j : Fin m, (j : ℕ) < k ∧ w ∈ Y j
      · obtain ⟨j, hj, hwj⟩ := hw
        rw [donate_of_mem h.disjoint a b pair z₁ hj hwj, h.same j w hwj]
        exact both_ne h hui hwj hadj
      · push Not at hw
        rw [donate_of_not_mem Y a b pair z₁ hw]
        exact cross_ne h hi hui hw hadj
    · push Not at hu
      rw [donate_of_not_mem Y a b pair z₁ hu]
      by_cases hw : ∃ j : Fin m, (j : ℕ) < k ∧ w ∈ Y j
      · obtain ⟨j, hj, hwj⟩ := hw
        rw [donate_of_mem h.disjoint a b pair z₁ hj hwj, h.same j w hwj]
        exact fun e => cross_ne h hj hwj hu hadj.symm e.symm
      · push Not at hw
        rw [donate_of_not_mem Y a b pair z₁ hw]
        exact hp.2 u w hadj

omit [Fintype W] in
/-- Step `i` changes only the island `Y i`. -/
theorem donate_local {Y : Fin m → Finset W} (hdisj : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (a b : ℕ) (pair : Fin m → ℕ × ℕ) (z₁ : W → ℕ) (i : Fin m) {v : W} (hv : v ∉ Y i) :
    donate Y a b pair z₁ ((i : ℕ) + 1) v = donate Y a b pair z₁ (i : ℕ) v := by
  by_cases h : ∃ j : Fin m, (j : ℕ) < (i : ℕ) + 1 ∧ v ∈ Y j
  · obtain ⟨j, hj, hvj⟩ := h
    have hji : j ≠ i := fun e => hv (e ▸ hvj)
    have hj' : (j : ℕ) < (i : ℕ) := by
      have : (j : ℕ) ≠ (i : ℕ) := fun e => hji (Fin.ext e)
      omega
    rw [donate_of_mem hdisj a b pair z₁ hj hvj, donate_of_mem hdisj a b pair z₁ hj' hvj]
  · push Not at h
    rw [donate_of_not_mem Y a b pair z₁ h,
      donate_of_not_mem Y a b pair z₁ (fun j hj => h j (by omega))]

/-- The replacement phase is a walk over the blocks of the islands. -/
theorem donate_walk {β : Type*} {part : β → Finset W} {Y : Fin m → Finset W} {a b : ℕ}
    {pair : Fin m → ℕ × ℕ} {z z₁ : W → ℕ} (h : DonateHyp G L a b Y pair z z₁)
    (blk : ℕ → β) (hblk : ∀ i : Fin m, Y i = part (blk i)) :
    IsWalk G L part (donate Y a b pair z₁) m blk := by
  refine ⟨fun k _ => donate_mem h k, fun k hk v hv => ?_⟩
  have e := hblk ⟨k, hk⟩
  simp only at e
  rw [← e] at hv
  exact donate_local h.disjoint a b pair z₁ ⟨k, hk⟩ hv

/-- New users of the pair at step `i` are donor positions of `Y i`. -/
theorem donate_new_users {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ}
    {z z₁ : W → ℕ} (h : DonateHyp G L a b Y pair z z₁) (i : Fin m) {w : W}
    (hw : donate Y a b pair z₁ ((i : ℕ) + 1) w = a ∨ donate Y a b pair z₁ ((i : ℕ) + 1) w = b)
    (hne : donate Y a b pair z₁ ((i : ℕ) + 1) w ≠ donate Y a b pair z₁ (i : ℕ) w) :
    w ∈ Y i ∧ (z w = (pair i).1 ∨ z w = (pair i).2) := by
  by_cases hwi : w ∈ Y i
  · refine ⟨hwi, ?_⟩
    rw [donate_of_mem h.disjoint a b pair z₁ (Nat.lt_succ_self _) hwi, h.same i w hwi] at hw
    exact (dsw_pair_iff h.ne (h.distinct i)).mp hw
  · exact absurd (donate_local h.disjoint a b pair z₁ i hwi) hne

/-- A user of the pair on `Y i` changes colour at step `i`. -/
theorem donate_changes_user {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ}
    {z z₁ : W → ℕ} (h : DonateHyp G L a b Y pair z z₁) (i : Fin m) {v : W} (hv : v ∈ Y i)
    (hu : z v = a ∨ z v = b) : donate Y a b pair z₁ ((i : ℕ) + 1) v ≠ z v := by
  rw [donate_of_mem h.disjoint a b pair z₁ (Nat.lt_succ_self _) hv, h.same i v hv]
  intro e
  exact dsw_user_out h.ne (h.distinct i) hu (e.symm ▸ hu)

/-- After all replacements, undoing them recovers `z₁`. -/
theorem undo_donate {Y : Fin m → Finset W} {a b : ℕ} {pair : Fin m → ℕ × ℕ} {z z₁ : W → ℕ}
    (h : DonateHyp G L a b Y pair z z₁) (k : ℕ) :
    donate Y a b pair (donate Y a b pair z₁ k) k = z₁ := by
  funext v
  by_cases hv : ∃ i : Fin m, (i : ℕ) < k ∧ v ∈ Y i
  · obtain ⟨i, hi, hvi⟩ := hv
    rw [donate_of_mem h.disjoint a b pair _ hi hvi, donate_of_mem h.disjoint a b pair z₁ hi hvi]
    exact dsw_inv h.ne (h.distinct i) _
  · push Not at hv
    rw [donate_of_not_mem Y a b pair _ hv, donate_of_not_mem Y a b pair z₁ hv]

end Endpoint.External.Route
