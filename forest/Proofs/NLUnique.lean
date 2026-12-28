import Proofs.NLFlags
import Proofs.NLLayer

/-! Proposition 7.2, pairs of colors read at exactly one position. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positions of `S` using a color of the pair. -/
def pos (S : Finset V) (x : V → ℕ) (a b : ℕ) : Finset V := S.filter fun j => x j = a ∨ x j = b

/-- The labels at the other positions, and zero elsewhere. -/
def key (S : Finset V) (i : V) (x : V → ℕ) : V → ℕ := fun j => if j ∈ S ∧ j ≠ i then x j else 0

/-- Colors for `i` that differ from the other observed labels. -/
def room (A : V → Finset ℕ) (S : Finset V) (i : V) (z : V → ℕ) : Finset ℕ :=
  (A i).filter fun c => ∀ j ∈ S, j ≠ i → z j ≠ c

theorem room_key (A : V → Finset ℕ) (S : Finset V) (i : V) (x : V → ℕ) :
    room A S i (key S i x) = room A S i x := by
  unfold room
  refine filter_congr fun c _ => ?_
  refine forall₂_congr fun j hj => forall_congr' fun hji => ?_
  simp [key, hj, hji]

/-- The site `i` lies in an active tree of the pair. -/
def act (H : SimpleGraph V) [DecidableRel H.Adj] (A : V → Finset ℕ) (i : V) (a b : ℕ)
    (x : V → ℕ) : Prop := ∃ D ∈ trees H A x a b, i ∈ D

instance (H : SimpleGraph V) [DecidableRel H.Adj] (A : V → Finset ℕ) (i : V) (a b : ℕ) :
    DecidablePred (act H A i a b) := fun _ => by unfold act; infer_instance

section Instance

variable {H : SimpleGraph V} [DecidableRel H.Adj] {A : V → Finset ℕ} {S : Finset V} {i : V}
  {u : (V → ℕ) → ℝ} {x : V → ℕ} {a b : ℕ}

theorem act_comm : act H A i a b x ↔ act H A i b a x := by
  unfold act; rw [trees_comm]

theorem act_flip {T : Finset (Finset V)} (hT : T ⊆ trees H A x a b) :
    act H A i a b (flip x a b T) ↔ act H A i a b x := by
  unfold act; rw [trees_flip hT]

theorem pos_flip (T : Finset (Finset V)) : pos S (flip x a b T) a b = pos S x a b := by
  unfold pos
  exact filter_congr fun j _ => flip_in_pair x a b T j

/-- No active tree meets the observed sites, so the cube variance is zero. -/
theorem cv_untouched (hu : LocalTo S u) (h : ∀ j ∈ S, ¬ act H A j a b x) : cv H A u x a b = 0 := by
  refine sum_eq_zero fun K hK => ?_
  obtain ⟨hne, hK⟩ := mem_erase.mp hK
  obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hne
  rw [hat_eq_zero_of_local hu (mem_powerset.mp hK hD) hD fun j hj hjS =>
    h j hjS ⟨D, mem_powerset.mp hK hD, hj⟩]
  norm_num

theorem not_act_of_pos {j : V} (h : j ∉ pos S x a b) (hj : j ∈ S) : ¬ act H A j a b x := by
  rintro ⟨D, hD, hjD⟩
  exact h (mem_filter.mpr ⟨hj, ((mem_trees_spec hD).2 j hjD).1⟩)

theorem eq_update_key (hu : LocalTo S u) (x : V → ℕ) :
    u x = u (Function.update (key S i x) i (x i)) := by
  refine hu _ _ fun j hj => ?_
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
  · rw [Function.update_of_ne hji]; simp [key, hj, hji]

/-- The cube variance seen by a single position. -/
theorem cv_unique (hu : LocalTo S u) (hp : pos S x a b = {i}) :
    cv H A u x a b = if act H A i a b x then
      (u (Function.update (key S i x) i a) - u (Function.update (key S i x) i b)) ^ 2 / 4
      else 0 := by
  have hother : ∀ j ∈ S, j ≠ i → ¬ (x j = a ∨ x j = b) := fun j hj hji h => by
    have : j ∈ pos S x a b := mem_filter.mpr ⟨hj, h⟩
    rw [hp, mem_singleton] at this
    exact hji this
  split_ifs with h
  swap
  · refine cv_untouched hu fun j hj => ?_
    by_cases hji : j = i
    · subst hji; exact h
    · exact not_act_of_pos (by rw [hp, mem_singleton]; exact hji) hj
  obtain ⟨D, hD, hiD⟩ := h
  have hD' := singleton_subset_iff.mpr hD
  -- Only the mode marking the tree of `i` survives.
  have hz : ∀ K ∈ (trees H A x a b).powerset.erase ∅, K ≠ {D} → hat H A u x a b K = 0 := by
    intro K hK hne
    obtain ⟨h0, hK⟩ := mem_erase.mp hK
    have hK := mem_powerset.mp hK
    obtain ⟨E, hE, hED⟩ : ∃ E ∈ K, E ≠ D := by
      by_contra hc
      push Not at hc
      rcases subset_singleton_iff.mp (fun E hE => mem_singleton.mpr (hc E hE) : K ⊆ {D}) with h | h
      · exact h0 h
      · exact hne h
    refine hat_eq_zero_of_local hu (hK hE) hE fun j hj hjS => ?_
    by_cases hji : j = i
    · subst hji; exact hED (tree_unique (hK hE) hD hj hiD)
    · exact hother j hjS hji ((mem_trees_spec (hK hE)).2 j hj).1
  have hmem : ({D} : Finset (Finset V)) ∈ (trees H A x a b).powerset.erase ∅ :=
    mem_erase.mpr ⟨singleton_ne_empty D, mem_powerset.mpr hD'⟩
  have hcv : cv H A u x a b = hat H A u x a b {D} ^ 2 :=
    sum_eq_single_of_mem _ hmem fun K hK hne => by rw [hz K hK hne]; norm_num
  have e0 := flip_inversion (H := H) (L := A) (x := x) (a := a) (b := b) u (empty_subset _)
  have e1 := flip_inversion (H := H) (L := A) (x := x) (a := a) (b := b) u hD'
  have he : (∅ : Finset (Finset V)) ∈ (trees H A x a b).powerset := empty_mem_powerset _
  rw [← add_sum_erase _ _ he, sum_eq_single_of_mem _ hmem fun K hK hne => by
    rw [hz K hK hne, mul_zero]] at e0 e1
  rw [flip_empty] at e0
  have c1 : chi {D} (∅ : Finset (Finset V)) = 1 := by simp [chi]
  have c2 : chi {D} ({D} : Finset (Finset V)) = -1 := by simp [chi]
  have c3 : ∀ T : Finset (Finset V), chi ∅ T = 1 := chi_empty_left
  rw [c1, c3] at e0
  rw [c2, c3] at e1
  have hd : u x - u (flip x a b {D}) = 2 * hat H A u x a b {D} := by linarith
  have hk : key S i (flip x a b {D}) = key S i x := by
    funext j
    unfold key
    split_ifs with hj
    · by_cases hjD : j ∈ D
      · exact absurd ((mem_trees_spec hD).2 j hjD).1 (hother j hj.1 hj.2)
      · exact flip_off hjD
    · rfl
  have hfi : flip x a b {D} i = Equiv.swap a b (x i) := by
    rw [flip_apply, if_pos ⟨D, mem_singleton_self _, hiD⟩]
  rw [eq_update_key (i := i) hu x, eq_update_key (i := i) hu (flip x a b {D}), hk, hfi] at hd
  rw [hcv]
  rcases ((mem_trees_spec hD).2 i hiD).1 with h | h
  · rw [h, Equiv.swap_apply_left] at hd
    rw [hd]; ring
  · rw [h, Equiv.swap_apply_right] at hd
    have : u (Function.update (key S i x) i a) - u (Function.update (key S i x) i b) =
      -(2 * hat H A u x a b {D}) := by rw [← hd]; ring
    rw [this]; ring

variable (H A S i) in
/-- Number of colorings with a given color at `i`, given labels elsewhere on `S`,
and an active tree through `i`. -/
def tally (z : V → ℕ) (a b c : ℕ) : ℝ :=
  ∑ x ∈ Ω H A, if key S i x = z ∧ x i = c ∧ act H A i a b x then 1 else 0

/-- Reversing all signs of the cube matches the two orientations. -/
theorem tally_swap {z : V → ℕ} (hz : ∀ j ∈ S, j ≠ i → z j ≠ a ∧ z j ≠ b) :
    tally H A S i z a b a = tally H A S i z a b b := by
  let φ : (V → ℕ) → V → ℕ := fun x => flip x a b (trees H A x a b)
  have hφ : ∀ x, φ (φ x) = x := fun x => by
    simp only [φ]
    rw [trees_flip Subset.rfl, flip_flip Subset.rfl Subset.rfl, symmDiff_self, bot_eq_empty,
      flip_empty]
  have hΩ : ∀ x ∈ Ω H A, φ x ∈ Ω H A := fun x hx => flip_mem hx Subset.rfl
  have hkey : ∀ x, key S i x = z → key S i (φ x) = z := by
    intro x hx
    rw [← hx]
    funext j
    unfold key
    split_ifs with hj
    · refine flip_apply_of_forall (fun D hD hjD => ?_) x
      have h1 := ((mem_trees_spec hD).2 j hjD).1
      have h2 := hz j hj.1 hj.2
      rw [← hx] at h2
      simp only [key, if_pos hj] at h2
      tauto
    · rfl
  have hact : ∀ x, act H A i a b (φ x) ↔ act H A i a b x := fun x => act_flip Subset.rfl
  have hval : ∀ x, act H A i a b x → φ x i = Equiv.swap a b (x i) := by
    rintro x ⟨D, hD, hi⟩
    simp only [φ]
    rw [flip_apply, if_pos ⟨D, hD, hi⟩]
  unfold tally
  refine sum_nbij' φ φ hΩ hΩ (fun x _ => hφ x) (fun x _ => hφ x) fun x _ => ?_
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hkey x h1, by rw [hval x h3, h2, Equiv.swap_apply_left], (hact x).mpr h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h3' := (hact x).mp h3
    refine ⟨by rw [← hφ x]; exact hkey _ h1, ?_, h3'⟩
    have := hval (φ x) h3
    rw [hφ, h2, Equiv.swap_apply_right] at this
    exact this

theorem tally_comm (z : V → ℕ) (c : ℕ) : tally H A S i z a b c = tally H A S i z b a c := by
  unfold tally
  exact sum_congr rfl fun x _ => if_congr (by rw [act_comm]) rfl rfl

/-- All colorings of one instance, for one pair of colors read at `i` only. -/
theorem unique_instance (hu : LocalTo S u) (hab : a ≠ b) {Z : Finset (V → ℕ)}
    (hZ : ∀ x ∈ Ω H A, key S i x ∈ Z) :
    2 * ∑ x ∈ Ω H A, (if pos S x a b = {i} then cv H A u x a b else 0) ≤
      ∑ z ∈ Z, (if a ∈ room A S i z ∧ b ∈ room A S i z then
        (u (Function.update z i a) - u (Function.update z i b)) ^ 2 * tally H A S i z a b a
          else 0) := by
  let g : (V → ℕ) → ℝ := fun z =>
    (u (Function.update z i a) - u (Function.update z i b)) ^ 2 / 2
  have hg : ∀ z, 0 ≤ g z := fun z => by positivity
  have point : ∀ x ∈ Ω H A, 2 * (if pos S x a b = {i} then cv H A u x a b else 0) ≤
      ∑ z ∈ Z, if a ∈ room A S i z ∧ b ∈ room A S i z then
        g z * ((if key S i x = z ∧ x i = a ∧ act H A i a b x then 1 else 0) +
          if key S i x = z ∧ x i = b ∧ act H A i a b x then 1 else 0) else 0 := by
    intro x hx
    have hnn : ∀ z ∈ Z, 0 ≤ if a ∈ room A S i z ∧ b ∈ room A S i z then
        g z * ((if key S i x = z ∧ x i = a ∧ act H A i a b x then 1 else 0) +
          if key S i x = z ∧ x i = b ∧ act H A i a b x then (1 : ℝ) else 0) else 0 := by
      intro z _
      have := hg z
      split_ifs <;> simp [this]
    split_ifs with hp
    swap
    · rw [mul_zero]; exact sum_nonneg hnn
    rw [cv_unique hu hp]
    split_ifs with ha
    swap
    · rw [mul_zero]; exact sum_nonneg hnn
    refine le_trans (le_of_eq ?_) (single_le_sum hnn (hZ x hx))
    have hroom : a ∈ room A S i (key S i x) ∧ b ∈ room A S i (key S i x) := by
      rw [room_key]
      obtain ⟨D, hD, hi⟩ := ha
      obtain ⟨-, h1, h2⟩ := (mem_trees_spec hD).2 i hi
      have h0 : ∀ j ∈ S, j ≠ i → ¬ (x j = a ∨ x j = b) := fun j hj hji h => by
        have : j ∈ pos S x a b := mem_filter.mpr ⟨hj, h⟩
        rw [hp, mem_singleton] at this
        exact hji this
      exact ⟨mem_filter.mpr ⟨h1, fun j hj hji h => h0 j hj hji (Or.inl h)⟩,
        mem_filter.mpr ⟨h2, fun j hj hji h => h0 j hj hji (Or.inr h)⟩⟩
    rw [if_pos hroom]
    have hxi : x i = a ∨ x i = b := by
      have : i ∈ pos S x a b := by rw [hp]; exact mem_singleton_self i
      exact (mem_filter.mp this).2
    have h1 : (if key S i x = key S i x ∧ x i = a ∧ act H A i a b x then (1 : ℝ) else 0) +
        (if key S i x = key S i x ∧ x i = b ∧ act H A i a b x then 1 else 0) = 1 := by
      rcases hxi with h | h
      · rw [if_pos ⟨rfl, h, ha⟩, if_neg fun h' => hab (h ▸ h'.2.1), add_zero]
      · rw [if_neg fun h' => hab (h'.2.1.symm.trans h), if_pos ⟨rfl, h, ha⟩, zero_add]
    rw [h1]
    simp only [g]
    ring
  rw [mul_sum]
  refine (sum_le_sum point).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hr : a ∈ room A S i z ∧ b ∈ room A S i z
  · simp only [if_pos hr]
    rw [← mul_sum, sum_add_distrib]
    change g z * (tally H A S i z a b a + tally H A S i z a b b) = _
    have hz : ∀ j ∈ S, j ≠ i → z j ≠ a ∧ z j ≠ b := fun j hj hji =>
      ⟨(mem_filter.mp hr.1).2 j hj hji, (mem_filter.mp hr.2).2 j hj hji⟩
    rw [← tally_swap hz]
    simp only [g]
    ring
  · simp only [if_neg hr, sum_const_zero]

end Instance

end
end NL
