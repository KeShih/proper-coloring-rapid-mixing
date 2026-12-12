import Endpoint.External.JointSupportSweep
import Endpoint.External.JointSupportRetain

/-! # The two island updates

`condLaw Y` redraws the island `Y` from its true conditional law given the
exterior (uniform on `pinned G (unifList q) Y x`). `redrawB D a b i` is the
biased redraw: among the colourings of `Y_i` with the same exterior and the
same retained support `R = R(Z_i)`, draw `y` with probability proportional
to `1 + k(Z_i(y))`; its normaliser is `biasNorm`.

The island update `update D a b` (one step, after each surviving sweep):
with all rates divided by `Z₀ = N (1 + σ (1 + 2q))`,
* at rate one for each `i`, redraw `Y_i` from `condLaw` if `test` holds
  (`T_i^Y ≤ β q` and `Y_i` broad), otherwise hold;
* at rate `σ (1 + k(Z_i))` for each `i`, make the biased redraw;
* hold with the remaining probability (`holdRate`).
Skipped rate-one attempts are included in `holdRate`. Each island part
`islandPart` is symmetric, which is detailed balance for the uniform law
(`islandPart_symm`); the transition weight of the biased redraw is the
symmetric product `(1 + k)(1 + k')` divided by a common normaliser.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- Redraw `Y` from the true conditional law given the exterior. -/
def condLaw (Y : Finset W) : St G q → St G q → ℝ := fun x y =>
  if ∀ v, v ∉ Y → y.1 v = x.1 v then
    1 / ((Pinning.pinned G (unifList q) Y x.1).card : ℝ) else 0

variable {G q}

/-- The test of the rate-one redraw: small incidence and a broad island. -/
def test (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : W → ℕ) : Prop :=
  (incidence G D.F a b i x : ℝ) ≤ beta D * q ∧ Broad G q (beta D) (D.F.Y i) a b x

instance (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : W → ℕ) : Decidable (test D a b i x) := by
  unfold test; infer_instance

/-- The normaliser `Σ_{u : R(u) = R} (1 + k(u)) H_i(u)` of the biased redraw at the
exterior of `x`, with `R = R(Z_i(x))`. -/
def biasNorm (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : W → ℕ) : ℝ :=
  ∑ y ∈ Pinning.pinned G (unifList q) (D.F.Y i) x with
      retained G (D.F.Y i) (supp (D.F.Y i) a b y) = retained G (D.F.Y i) (supp (D.F.Y i) a b x),
    (1 + (ksize (supp (D.F.Y i) a b y) : ℝ))

/-- The biased redraw of `Y_i`. -/
def redrawB (D : Data G q) (a b : ℕ) (i : Fin D.F.N) : St G q → St G q → ℝ := fun x y =>
  if (∀ v, v ∉ D.F.Y i → y.1 v = x.1 v) ∧
      retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) then
    (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) / biasNorm D a b i x.1
  else 0

/-- The off-diagonal part of the island update contributed by island `i`. -/
def islandPart (D : Data G q) (a b : ℕ) (i : Fin D.F.N) : St G q → St G q → ℝ := fun x y =>
  ((if test D a b i x.1 then condLaw G q (D.F.Y i) x y else 0) +
    sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ)) * redrawB D a b i x y) / Z0 D

/-- The holding probability. -/
def holdRate (D : Data G q) (a b : ℕ) (x : St G q) : ℝ :=
  1 - (∑ i, ((if test D a b i x.1 then (1 : ℝ) else 0) +
    sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ)))) / Z0 D

/-- The island update. -/
def update (D : Data G q) (a b : ℕ) : St G q → St G q → ℝ := fun x y =>
  ∑ i, islandPart D a b i x y + if x = y then holdRate D a b x else 0

theorem condLaw_nonneg (Y : Finset W) (x y : St G q) : 0 ≤ condLaw G q Y x y := by
  unfold condLaw
  split <;> positivity

/-- Sums over the states agreeing with `x` off `Y` are sums over the pinned fiber. -/
private theorem sum_agree_pinned (Y : Finset W) (x : W → ℕ) (P : (W → ℕ) → Prop)
    [DecidablePred P] (g : (W → ℕ) → ℝ) :
    ∑ y : St G q with ((∀ v, v ∉ Y → y.1 v = x v) ∧ P y.1), g y.1 =
      ∑ y ∈ Pinning.pinned G (unifList q) Y x with P y, g y := by
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold Pinning.pinned
  rw [Finset.sum_filter]
  rw [← Finset.sum_coe_sort (Ω G (unifList q))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : ∀ v, v ∉ Y → y.1 v = x v <;> by_cases h2 : P y.1 <;> simp [h1, h2]

/-- The pinned fiber depends only on the exterior. -/
private theorem pinned_congr {Y : Finset W} {x y : W → ℕ} (h : ∀ v, v ∉ Y → y v = x v) :
    Pinning.pinned G (unifList q) Y y = Pinning.pinned G (unifList q) Y x := by
  unfold Pinning.pinned
  refine Finset.filter_congr fun τ _ => ?_
  exact forall_congr' fun v => imp_congr_right fun hv => by rw [h v hv]

theorem condLaw_row (Y : Finset W) (x : St G q) : ∑ y, condLaw G q Y x y = 1 := by
  unfold condLaw
  rw [← Finset.sum_filter]
  have h := sum_agree_pinned (G := G) (q := q) Y x.1 (fun _ => True)
    (fun _ => 1 / ((Pinning.pinned G (unifList q) Y x.1).card : ℝ))
  simp only [and_true] at h
  rw [h, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Pinning.pinned G (unifList q) Y x.1).card := by
    exact_mod_cast (Pinning.pinned_nonempty x.2 Y).card_pos
  field_simp

theorem condLaw_symm (Y : Finset W) (x y : St G q) : condLaw G q Y x y = condLaw G q Y y x := by
  unfold condLaw
  by_cases h : ∀ v, v ∉ Y → y.1 v = x.1 v
  · have h' : ∀ v, v ∉ Y → x.1 v = y.1 v := fun v hv => (h v hv).symm
    rw [if_pos h, if_pos h', pinned_congr h]
  · have h' : ¬ ∀ v, v ∉ Y → x.1 v = y.1 v := fun h' => h fun v hv => (h' v hv).symm
    rw [if_neg h, if_neg h']

/-- The test depends only on the exterior of `Y_i`. -/
theorem test_congr (D : Data G q) (a b : ℕ) (i : Fin D.F.N) {x y : W → ℕ}
    (h : ∀ v, v ∉ D.F.Y i → x v = y v) : test D a b i x ↔ test D a b i y := by
  unfold test
  rw [incidence_congr D.F a b i (x := x) (y := y) ?_, broad_congr h]
  intro j hj v hv
  exact h v (Finset.disjoint_left.mp (D.F.disjoint j i hj) hv)

/-- `x` lies in its own fiber, so the normaliser is at least one. -/
private theorem one_le_biasNorm (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    1 ≤ biasNorm D a b i x.1 := by
  unfold biasNorm
  have hx : x.1 ∈ (Pinning.pinned G (unifList q) (D.F.Y i) x.1).filter (fun y =>
      retained G (D.F.Y i) (supp (D.F.Y i) a b y) =
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2, fun _ _ => rfl⟩, rfl⟩
  have hk : (0 : ℝ) ≤ (ksize (supp (D.F.Y i) a b x.1) : ℝ) := Nat.cast_nonneg _
  calc (1 : ℝ) ≤ 1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ) := by linarith
    _ ≤ _ := Finset.single_le_sum (f := fun y => (1 + (ksize (supp (D.F.Y i) a b y) : ℝ)))
          (fun y _ => by positivity) hx

theorem redrawB_nonneg (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x y : St G q) :
    0 ≤ redrawB D a b i x y := by
  unfold redrawB
  split
  · exact div_nonneg (by positivity) (by linarith [one_le_biasNorm D a b i x])
  · exact le_rfl

theorem redrawB_row (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    ∑ y, redrawB D a b i x y = 1 := by
  unfold redrawB
  rw [← Finset.sum_filter, ← Finset.sum_div]
  have h := sum_agree_pinned (G := G) (q := q) (D.F.Y i) x.1
    (fun y => retained G (D.F.Y i) (supp (D.F.Y i) a b y) =
      retained G (D.F.Y i) (supp (D.F.Y i) a b x.1))
    (fun y => 1 + (ksize (supp (D.F.Y i) a b y) : ℝ))
  rw [h]
  have h1 := one_le_biasNorm D a b i x
  unfold biasNorm at h1 ⊢
  exact div_self (by linarith)

/-- Detailed balance of the biased redraw at attempt rate `1 + k`. -/
theorem redrawB_balance (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x y : St G q) :
    (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ)) * redrawB D a b i x y =
      (1 + (ksize (supp (D.F.Y i) a b y.1) : ℝ)) * redrawB D a b i y x := by
  unfold redrawB
  by_cases h : (∀ v, v ∉ D.F.Y i → y.1 v = x.1 v) ∧
      retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) =
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1)
  · have h' : (∀ v, v ∉ D.F.Y i → x.1 v = y.1 v) ∧
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) =
          retained G (D.F.Y i) (supp (D.F.Y i) a b y.1) :=
      ⟨fun v hv => (h.1 v hv).symm, h.2.symm⟩
    rw [if_pos h, if_pos h']
    have hB : biasNorm D a b i y.1 = biasNorm D a b i x.1 := by
      unfold biasNorm
      rw [pinned_congr h.1, h.2]
    rw [hB]
    ring
  · have h' : ¬ ((∀ v, v ∉ D.F.Y i → x.1 v = y.1 v) ∧
        retained G (D.F.Y i) (supp (D.F.Y i) a b x.1) =
          retained G (D.F.Y i) (supp (D.F.Y i) a b y.1)) :=
      fun h' => h ⟨fun v hv => (h'.1 v hv).symm, h'.2.symm⟩
    rw [if_neg h, if_neg h']
    ring

/-- Each island's contribution satisfies detailed balance under `μ`. -/
theorem islandPart_symm (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x y : St G q) :
    islandPart D a b i x y = islandPart D a b i y x := by
  unfold islandPart
  have h1 : (if test D a b i x.1 then condLaw G q (D.F.Y i) x y else 0) =
      (if test D a b i y.1 then condLaw G q (D.F.Y i) y x else 0) := by
    by_cases hagree : ∀ v, v ∉ D.F.Y i → y.1 v = x.1 v
    · have ht : test D a b i x.1 ↔ test D a b i y.1 :=
        test_congr D a b i fun v hv => (hagree v hv).symm
      rw [condLaw_symm (D.F.Y i) x y]
      by_cases hx : test D a b i x.1
      · rw [if_pos hx, if_pos (ht.mp hx)]
      · rw [if_neg hx, if_neg (fun hy => hx (ht.mpr hy))]
    · have h0 : condLaw G q (D.F.Y i) x y = 0 := by
        unfold condLaw; rw [if_neg hagree]
      have h0' : condLaw G q (D.F.Y i) y x = 0 := by
        rw [← condLaw_symm]; exact h0
      rw [h0, h0']
      split_ifs <;> rfl
  rw [h1, mul_assoc, mul_assoc, redrawB_balance]

/-- An island part changes only its island. -/
theorem islandPart_frozen (D : Data G q) (a b : ℕ) (i : Fin D.F.N) {x y : St G q}
    (h : islandPart D a b i x y ≠ 0) : ∀ v, v ∉ D.F.Y i → y.1 v = x.1 v := by
  intro v hv
  by_contra hne
  apply h
  have h1 : condLaw G q (D.F.Y i) x y = 0 := by
    unfold condLaw; rw [if_neg (fun h' => hne (h' v hv))]
  have h2 : redrawB D a b i x y = 0 := by
    unfold redrawB; rw [if_neg (fun h' => hne (h'.1 v hv))]
  unfold islandPart
  rw [h1, h2]
  simp

/-- A colour class of a fine island has at most `q` vertices. -/
private theorem class_card_le (D : Data G q) (i : Fin D.F.N) (x : St G q) (c : ℕ) :
    ((D.F.Y i).filter fun v => x.1 v = c).card ≤ q := by
  set A := (D.F.Y i).filter fun v => x.1 v = c with hAdef
  rcases A.eq_empty_or_nonempty with hA | ⟨v, hv⟩
  · rw [hA]; simp
  have hvY : v ∈ D.F.Y i := (Finset.mem_filter.mp hv).1
  have hvc : x.1 v = c := (Finset.mem_filter.mp hv).2
  have hprop : ∀ u w, G.Adj u w → x.1 u ≠ x.1 w := (Finset.mem_filter.mp x.2).2
  have hdisj : Disjoint A (G.neighborFinset v ∩ D.F.Y i) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu').1
    exact hprop v u hadj (by rw [hvc, (Finset.mem_filter.mp hu).2])
  have hsub : A ∪ (G.neighborFinset v ∩ D.F.Y i) ⊆ D.F.Y i :=
    Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_right
  have hcard : A.card + Fine.degIn G (D.F.Y i) v ≤ (D.F.Y i).card := by
    unfold Fine.degIn
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hnd := D.F.nondeg i v hvY
  have hη := D.F.ηsmall
  have hηp := D.F.ηpos
  have hcard' : (A.card : ℝ) + Fine.degIn G (D.F.Y i) v ≤ (D.F.Y i).card := by
    exact_mod_cast hcard
  have h1 : (A.card : ℝ) ≤ 1 + 2 * D.F.η * q := by linarith
  have hq : (0 : ℝ) < q := by
    have hs := D.F.size_hi i
    have hc : (1 : ℝ) ≤ (D.F.Y i).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨v, hvY⟩
    nlinarith
  have h2 : (A.card : ℝ) < q + 1 := by nlinarith
  have h3 : A.card < q + 1 := by exact_mod_cast h2
  omega

/-- `k(Z_i) ≤ 2q`. -/
private theorem ksize_le (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    (ksize (supp (D.F.Y i) a b x.1) : ℝ) ≤ 2 * q := by
  have ha := class_card_le D i x a
  have hb := class_card_le D i x b
  have : ksize (supp (D.F.Y i) a b x.1) ≤ 2 * q := by
    unfold ksize supp
    simp only
    omega
  exact_mod_cast this

/-- The rate of island `i` before normalisation is at most `1 + σ (1 + 2q)`. -/
private theorem rate_le (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    (if test D a b i x.1 then (1 : ℝ) else 0) +
        sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ)) ≤
      1 + sigma D * (1 + 2 * (q : ℝ)) := by
  have hk := ksize_le D a b i x
  have hs := (sigma_spec D).1
  have ht : (if test D a b i x.1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  nlinarith

private theorem Z0_nonneg (D : Data G q) : 0 ≤ Z0 D := by
  unfold Z0
  have hs := (sigma_spec D).1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)

/-- The rate of island `i`: at most `1/N ≤ 1`. -/
theorem islandPart_row (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q) :
    ∑ y, islandPart D a b i x y =
      ((if test D a b i x.1 then (1 : ℝ) else 0) +
        sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ))) / Z0 D ∧
    ∑ y, islandPart D a b i x y ≤ 1 := by
  have hrow : ∑ y, islandPart D a b i x y =
      ((if test D a b i x.1 then (1 : ℝ) else 0) +
        sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ))) / Z0 D := by
    unfold islandPart
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, redrawB_row, mul_one]
    congr 2
    split_ifs
    · exact condLaw_row _ _
    · simp
  refine ⟨hrow, ?_⟩
  rw [hrow]
  have hN : (1 : ℝ) ≤ D.F.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  have hs := (sigma_spec D).1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hZ : 1 + sigma D * (1 + 2 * (q : ℝ)) ≤ Z0 D := by
    unfold Z0
    have hp : 0 ≤ 1 + sigma D * (1 + 2 * (q : ℝ)) := by nlinarith
    nlinarith
  have hZpos : 0 < Z0 D := by nlinarith
  rw [div_le_one hZpos]
  exact (rate_le D a b i x).trans hZ

private theorem islandPart_nonneg (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x y : St G q) :
    0 ≤ islandPart D a b i x y := by
  unfold islandPart
  have hs := (sigma_spec D).1
  refine div_nonneg (add_nonneg ?_ ?_) (Z0_nonneg D)
  · split_ifs
    · exact condLaw_nonneg _ _ _
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg hs.le (by positivity)) (redrawB_nonneg D a b i x y)

private theorem holdRate_nonneg (D : Data G q) (a b : ℕ) (x : St G q) :
    0 ≤ holdRate D a b x := by
  unfold holdRate
  have hsum : (∑ i, ((if test D a b i x.1 then (1 : ℝ) else 0) +
      sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ)))) ≤ Z0 D := by
    calc (∑ i, ((if test D a b i x.1 then (1 : ℝ) else 0) +
          sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ))))
        ≤ ∑ _i : Fin D.F.N, (1 + sigma D * (1 + 2 * (q : ℝ))) :=
          Finset.sum_le_sum fun i _ => rate_le D a b i x
      _ = Z0 D := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
  have := div_le_one_of_le₀ hsum (Z0_nonneg D)
  linarith

theorem update_nonneg (D : Data G q) (a b : ℕ) (x y : St G q) : 0 ≤ update D a b x y := by
  unfold update
  refine add_nonneg (Finset.sum_nonneg fun i _ => islandPart_nonneg D a b i x y) ?_
  split_ifs
  · exact holdRate_nonneg D a b x
  · exact le_rfl

theorem update_row (D : Data G q) (a b : ℕ) (x : St G q) : ∑ y, update D a b x y = 1 := by
  unfold update
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h : ∀ i, ∑ y, islandPart D a b i x y =
      ((if test D a b i x.1 then (1 : ℝ) else 0) +
        sigma D * (1 + (ksize (supp (D.F.Y i) a b x.1) : ℝ))) / Z0 D :=
    fun i => (islandPart_row D a b i x).1
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  unfold holdRate
  rw [Finset.sum_div]
  ring

theorem update_symm (D : Data G q) (a b : ℕ) (x y : St G q) :
    update D a b x y = update D a b y x := by
  unfold update
  congr 1
  · exact Finset.sum_congr rfl fun i _ => islandPart_symm D a b i x y
  · by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

end

end Endpoint.External.JointSupport
