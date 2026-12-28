import Potts.Mixing.EdgeEnergy

/-! Proposition 7.2, the step on one cube. Each mode of the sum of the observations
is charged to one lightest marked tree, and the capacity at that tree pays for it. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}

variable (H L) in
/-- Uniform variance on the cube through `x`, as the sum over nonempty modes. -/
def cv (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) : ℝ :=
  ∑ K ∈ (trees H L x a b).powerset.erase ∅, hat H L f x a b K ^ 2

theorem cv_nonneg (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) : 0 ≤ cv H L f x a b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cv_le (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) :
    cv H L f x a b ≤ (∑ T ∈ (trees H L x a b).powerset, f (flip x a b T) ^ 2) /
      2 ^ (trees H L x a b).card := by
  rw [← sum_hat_sq]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _

theorem hat_sub (f g : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (K : Finset (Finset V)) :
    hat H L (fun y => f y - g y) x a b K = hat H L f x a b K - hat H L g x a b K := by
  unfold hat
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun T _ => by ring

theorem hat_plus (f g : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (K : Finset (Finset V)) :
    hat H L (fun y => f y + g y) x a b K = hat H L f x a b K + hat H L g x a b K := by
  unfold hat
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun T _ => by ring

theorem hat_sums {ι : Type*} (s : Finset ι) (u : ι → (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ)
    (K : Finset (Finset V)) :
    hat H L (fun y => ∑ j ∈ s, u j y) x a b K = ∑ j ∈ s, hat H L (u j) x a b K := by
  unfold hat
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

theorem cv_shift (f : (V → ℕ) → ℝ) (c : ℝ) (x : V → ℕ) (a b : ℕ) :
    cv H L (fun y => f y - c) x a b = cv H L f x a b := by
  refine sum_congr rfl fun K hK => ?_
  obtain ⟨hne, hK⟩ := mem_erase.mp hK
  obtain ⟨D, hD⟩ := nonempty_iff_ne_empty.mpr hne
  have h0 : hat H L (fun _ => c) x a b K = 0 :=
    hat_eq_zero_of_local (U := ∅) (fun _ _ _ => rfl) (mem_powerset.mp hK hD) hD (by simp)
  rw [hat_sub f (fun _ => c), h0, sub_zero]

/-- Precomposition with one tree flip multiplies a mode by its sign at that tree. -/
theorem hat_comp {f : (V → ℕ) → ℝ} {x : V → ℕ} {a b : ℕ} {D : Finset V}
    (hD : D ∈ trees H L x a b) {K : Finset (Finset V)} (hK : K ⊆ trees H L x a b) :
    hat H L (fun y => f (flip y a b {D})) x a b K = chi K {D} * hat H L f x a b K := by
  have hD' := singleton_subset_iff.mpr hD
  rw [← hat_flip f hD' hK]
  unfold hat
  rw [trees_flip hD']
  congr 1
  refine sum_congr rfl fun R hR => ?_
  dsimp only
  rw [flip_flip (mem_powerset.mp hR) hD', flip_flip hD' (mem_powerset.mp hR), symmDiff_comm]

/-- Parseval for the odd part in one sign. -/
theorem odd_parseval {f : (V → ℕ) → ℝ} {x : V → ℕ} {a b : ℕ} {D : Finset V}
    (hD : D ∈ trees H L x a b) :
    4 * ∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L f x a b K ^ 2 =
      (∑ R ∈ (trees H L x a b).powerset,
        (f (flip x a b R) - f (flip (flip x a b R) a b {D})) ^ 2) /
          2 ^ (trees H L x a b).card := by
  have h := sum_hat_sq (H := H) (L := L) (fun y => f y - f (flip y a b {D})) x a b
  rw [← h, sum_filter, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  rw [hat_sub f (fun y => f (flip y a b {D})), hat_comp hD (mem_powerset.mp hK), chi]
  by_cases hDK : D ∈ K
  · rw [if_pos hDK, inter_singleton_of_mem hDK, card_singleton]
    ring
  · rw [if_neg hDK, inter_singleton_of_notMem hDK, card_empty]
    ring

/-- Cauchy--Schwarz with two reservations. -/
theorem two_shares {X Y b c w : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c ≤ w)
    (hX : b = 0 → X = 0) (hY : c = 0 → Y = 0) :
    (X + Y) ^ 2 / w ≤ X ^ 2 / b + Y ^ 2 / c := by
  rcases hb.eq_or_lt with h | hb
  · rw [hX h.symm, ← h]
    rcases hc.eq_or_lt with h' | hc
    · rw [hY h'.symm]; simp
    · simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hc (by linarith)
  rcases hc.eq_or_lt with h' | hc
  · rw [hY h'.symm, ← h']
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith)
  calc (X + Y) ^ 2 / w ≤ (X + Y) ^ 2 / (b + c) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hbc
    _ ≤ _ := by
        rw [div_add_div _ _ hb.ne' hc.ne', div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [sq_nonneg (X * c - Y * b)]

theorem flip_off {x : V → ℕ} {a b : ℕ} {D : Finset V} {i : V} (h : i ∉ D) :
    flip x a b {D} i = x i :=
  flip_apply_of_forall (by simpa using h) x

section Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : V → ℝ} {S : ι → Finset V} {t : ι → ℝ}
  {u : ι → (V → ℕ) → ℝ} {J : Finset ι} {W : (V → ℕ) → ℝ} {x : V → ℕ} {a b : ℕ}

/-- The observation `j` reads a site of `T`. -/
def meets (S : ι → Finset V) (T : Finset V) (j : ι) : Prop := ∃ i ∈ T, i ∈ S j

instance (T : Finset V) : DecidablePred (meets S T) := fun _ => by unfold meets; infer_instance

omit [Fintype V] in
theorem capacity (cap : ∀ i, ∑ j with i ∈ S j, t j ≤ w i) (ht : ∀ j, 0 < t j) (T : Finset V) :
    ∑ j with meets S T j, t j ≤ mass w T := by
  refine le_trans ?_ (sum_le_sum fun i (_ : i ∈ T) => cap i)
  have h : (univ.filter (meets S T)) ⊆ T.biUnion fun i => univ.filter fun j => i ∈ S j := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg h fun j _ _ => (ht j).le).trans ?_
  exact sum_biUnion_le_sum_sum' _ _ _ (fun j => (ht j).le)
where
  sum_biUnion_le_sum_sum' {α β : Type _} [DecidableEq β] (s : Finset α) (F : α → Finset β)
      (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) : ∑ b ∈ s.biUnion F, g b ≤ ∑ a ∈ s, ∑ b ∈ F a, g b := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have := sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := g)
      have h0 : 0 ≤ ∑ b ∈ F a ∩ s.biUnion F, g b := sum_nonneg fun _ _ => hg _
      linarith

/-- A tree missed by `J` is invisible to a function controlled by `J`. -/
theorem hat_missed (hu : ∀ j, LocalTo (S j) (u j))
    (hW : ∀ y z, |W y - W z| ≤ ∑ j ∈ J, |u j y - u j z|)
    {K : Finset (Finset V)} {D : Finset V} (hK : K ⊆ trees H L x a b) (hD : D ∈ K)
    (hm : ∀ j ∈ J, ¬ meets S D j) : hat H L W x a b K = 0 := by
  have hinv : ∀ y, W (flip y a b {D}) = W y := by
    intro y
    have h := hW (flip y a b {D}) y
    rw [sum_eq_zero fun j hj => ?_] at h
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
    · rw [hu j (flip y a b {D}) y fun i hi => flip_off fun hiD => hm j hj ⟨i, hiD, hi⟩,
        sub_self, abs_zero]
  have h := hat_comp (f := W) (hK hD) hK
  simp only [hinv] at h
  have hc : chi K {D} = -1 := by
    rw [chi, inter_singleton_of_mem hD, card_singleton, pow_one]
  rw [hc] at h
  linarith

/-- The modes charged to one tree. -/
theorem tree_charge (ht : ∀ j, 0 < t j) (hu : ∀ j, LocalTo (S j) (u j))
    (hW : ∀ y z, |W y - W z| ≤ ∑ j ∈ J, |u j y - u j z|)
    {D : Finset V} (hD : D ∈ trees H L x a b) :
    (∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L W x a b K ^ 2) /
        (∑ j ∈ J with meets S D j, t j) ≤
      ∑ j ∈ J with meets S D j,
        (∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L (u j) x a b K ^ 2) / t j := by
  set b' := ∑ j ∈ J with meets S D j, t j with hb'
  have hb0 : 0 ≤ b' := sum_nonneg fun j _ => (ht j).le
  have hR : 0 ≤ ∑ j ∈ J with meets S D j,
      (∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L (u j) x a b K ^ 2) / t j :=
    sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (ht j).le
  rcases hb0.eq_or_lt with h | hb
  · rw [← h, div_zero]; exact hR
  rw [div_le_iff₀ hb]
  have hsq : ∀ y, (W y - W (flip y a b {D})) ^ 2 ≤
      b' * ∑ j ∈ J with meets S D j, (u j y - u j (flip y a b {D})) ^ 2 / t j := by
    intro y
    have h1 : |W y - W (flip y a b {D})| ≤
        ∑ j ∈ J with meets S D j, |u j y - u j (flip y a b {D})| := by
      refine (hW _ _).trans (le_of_eq ?_)
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hm
      · rfl
      · rw [hu j (flip y a b {D}) y fun i hi => flip_off fun hiD => hm ⟨i, hiD, hi⟩,
          sub_self, abs_zero]
    have h2 := sq_sum_div_le_sum_sq_div (J.filter (meets S D))
      (fun j => |u j y - u j (flip y a b {D})|) (g := t) (fun j _ => ht j)
    rw [div_le_iff₀ hb] at h2
    simp only [sq_abs] at h2
    calc (W y - W (flip y a b {D})) ^ 2 = |W y - W (flip y a b {D})| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2.trans (le_of_eq (mul_comm _ _))
  have e1 := odd_parseval (f := W) hD
  have e2 := fun j => odd_parseval (f := u j) hD
  have hp : (0 : ℝ) < 2 ^ (trees H L x a b).card := by positivity
  have key : 4 * ∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L W x a b K ^ 2 ≤
      4 * ((∑ j ∈ J with meets S D j,
        (∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L (u j) x a b K ^ 2) / t j) * b') := by
    rw [e1, div_le_iff₀ hp]
    refine (sum_le_sum fun R _ => hsq (flip x a b R)).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    have : ∀ j ∈ J.filter (meets S D), ∑ R ∈ (trees H L x a b).powerset,
        (u j (flip x a b R) - u j (flip (flip x a b R) a b {D})) ^ 2 / t j =
        (4 * 2 ^ (trees H L x a b).card) *
          ((∑ K ∈ (trees H L x a b).powerset with D ∈ K, hat H L (u j) x a b K ^ 2) / t j) := by
      intro j _
      have := e2 j
      rw [eq_div_iff hp.ne'] at this
      rw [← sum_div, ← this]
      ring
    rw [sum_congr rfl this, ← mul_sum]
    ring
  linarith

/-- The inequality on one cube, with the family `J` of single sites replaced by any
function that is 1-Lipschitz in each of its readings. -/
theorem cube_step (ht : ∀ j, 0 < t j)
    (cap : ∀ i, ∑ j with i ∈ S j, t j ≤ w i) (hu : ∀ j, LocalTo (S j) (u j))
    (hJ : ∀ j ∈ J, (S j).card = 1)
    (hW : ∀ y z, |W y - W z| ≤ ∑ j ∈ J, |u j y - u j z|) (x : V → ℕ) (a b : ℕ) :
    ∑ K ∈ (trees H L x a b).powerset,
        hat H L (fun y => W y + ∑ j ∈ univ \ J, u j y) x a b K ^ 2 / mmin w K ≤
      ∑ j, cv H L (u j) x a b / t j := by
  classical
  set P := (trees H L x a b).powerset
  -- A lightest tree of every marking.
  let C : Finset (Finset V) → Finset V := fun K =>
    if h : K.Nonempty then (exists_wins w h).choose else ∅
  have hC : ∀ K ∈ P.erase ∅, Wins w K (C K) := by
    intro K hK
    have h := nonempty_iff_ne_empty.mpr (mem_erase.mp hK).1
    simp only [C, dif_pos h]
    exact (exists_wins w h).choose_spec
  have hsub : ∀ K ∈ P.erase ∅, K ⊆ trees H L x a b := fun K hK =>
    mem_powerset.mp (mem_erase.mp hK).2
  have mode : ∀ K ∈ P.erase ∅,
      hat H L (fun y => W y + ∑ j ∈ univ \ J, u j y) x a b K ^ 2 / mmin w K ≤
        hat H L W x a b K ^ 2 / (∑ j ∈ J with meets S (C K) j, t j) +
          ∑ j ∈ univ \ J, hat H L (u j) x a b K ^ 2 / t j := by
    intro K hK
    have hCK := hC K hK
    have hCt := hsub K hK hCK.1
    have e : ∑ j ∈ univ \ J, hat H L (u j) x a b K =
        ∑ j ∈ (univ \ J).filter (meets S (C K)), hat H L (u j) x a b K := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact hat_eq_zero_of_local (hu j) hCt hCK.1 fun i hi hij => h ⟨i, hi, hij⟩
    rw [mmin_eq_of_wins hCK, hat_plus, hat_sums, e]
    refine (two_shares (b := ∑ j ∈ J with meets S (C K) j, t j)
      (c := ∑ j ∈ (univ \ J).filter (meets S (C K)), t j)
      (sum_nonneg fun j _ => (ht j).le) (sum_nonneg fun j _ => (ht j).le) ?_ ?_ ?_).trans
      (add_le_add le_rfl ?_)
    · refine le_trans (le_of_eq ?_) (capacity cap ht (C K))
      rw [← sum_union, ← filter_union, union_sdiff_of_subset (subset_univ J)]
      exact disjoint_filter_filter disjoint_sdiff
    · intro h0
      refine hat_missed hu hW (hsub K hK) hCK.1 fun j hj hmj => ?_
      have := (sum_eq_zero_iff_of_nonneg fun j _ => (ht j).le).mp h0 j (mem_filter.mpr ⟨hj, hmj⟩)
      exact (ht j).ne' this
    · intro h0
      refine sum_eq_zero fun j hj => ?_
      have := (sum_eq_zero_iff_of_nonneg fun j _ => (ht j).le).mp h0 j hj
      exact absurd this (ht j).ne'
    · refine (sq_sum_div_le_sum_sq_div _ _ fun j _ => ht j).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        div_nonneg (sq_nonneg _) (ht j).le
  have first : ∑ K ∈ P.erase ∅, hat H L W x a b K ^ 2 / (∑ j ∈ J with meets S (C K) j, t j) ≤
      ∑ j ∈ J, cv H L (u j) x a b / t j := by
    rw [← sum_fiberwise_of_maps_to (s := P.erase ∅) (t := trees H L x a b) (g := C)
      fun K hK => hsub K hK (hC K hK).1]
    calc _ ≤ ∑ D ∈ trees H L x a b, ∑ j ∈ J with meets S D j,
          (∑ K ∈ P with D ∈ K, hat H L (u j) x a b K ^ 2) / t j := by
          refine sum_le_sum fun D hD => le_trans ?_ (tree_charge ht hu hW hD)
          rw [sum_div]
          refine (le_of_eq (sum_congr rfl fun K hK => ?_)).trans
            (sum_le_sum_of_subset_of_nonneg (s := (P.erase ∅).filter fun K => C K = D) ?_ ?_)
          · rw [(mem_filter.mp hK).2]
          · intro K hK
            obtain ⟨hK, he⟩ := mem_filter.mp hK
            exact mem_filter.mpr ⟨(mem_erase.mp hK).2, he ▸ (hC K hK).1⟩
          · exact fun K _ _ => div_nonneg (sq_nonneg _) (sum_nonneg fun j _ => (ht j).le)
      _ = ∑ j ∈ J, (∑ D ∈ trees H L x a b with meets S D j,
          ∑ K ∈ P with D ∈ K, hat H L (u j) x a b K ^ 2) / t j := by
          simp only [sum_filter (p := fun j => meets S _ j)]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_div, sum_filter]
      _ ≤ _ := by
          refine sum_le_sum fun j hj => div_le_div_of_nonneg_right ?_ (ht j).le
          obtain ⟨i, hi⟩ := card_eq_one.mp (hJ j hj)
          have hone : ((trees H L x a b).filter fun D => meets S D j).card ≤ 1 := by
            rw [card_le_one]
            intro D hD E hE
            obtain ⟨hD, k, hk, hk'⟩ := mem_filter.mp hD
            obtain ⟨hE, l, hl, hl'⟩ := mem_filter.mp hE
            rw [hi, mem_singleton] at hk' hl'
            exact tree_unique hD hE (hk' ▸ hk) (hl' ▸ hl)
          rcases ((trees H L x a b).filter fun D => meets S D j).eq_empty_or_nonempty with h | h
          · rw [h, sum_empty]; exact cv_nonneg _ _ _ _
          · obtain ⟨D, hD⟩ := card_eq_one.mp (le_antisymm hone (card_pos.mpr h))
            rw [hD, sum_singleton]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
            intro K hK
            obtain ⟨hK, hDK⟩ := mem_filter.mp hK
            exact mem_erase.mpr ⟨(nonempty_iff_ne_empty.mp ⟨D, hDK⟩), hK⟩
  have second : ∑ K ∈ P.erase ∅, ∑ j ∈ univ \ J, hat H L (u j) x a b K ^ 2 / t j =
      ∑ j ∈ univ \ J, cv H L (u j) x a b / t j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (sum_div _ _ _).symm
  have h0 : hat H L (fun y => W y + ∑ j ∈ univ \ J, u j y) x a b ∅ ^ 2 / mmin w ∅ = 0 := by
    rw [mmin_empty, div_zero]
  rw [← add_sum_erase P _ (empty_mem_powerset _), h0, zero_add]
  refine (sum_le_sum mode).trans ?_
  rw [sum_add_distrib, second]
  have hs := sum_sdiff (f := fun j => cv H L (u j) x a b / t j) (subset_univ J)
  linarith

end Step

end
end NL
