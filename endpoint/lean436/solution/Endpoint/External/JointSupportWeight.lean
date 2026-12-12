import Endpoint.External.JointSupportDefs
import Endpoint.External.CompressionTransfer
import Endpoint.SupportBroad

/-! # The support weights `w_Y` of `eq:weight` and the moments `eq:moment`

Rows of an island `Y` are ordered by increasing internal nondegree
`D_v = islandNondeg G Y v`, ties broken by a fixed index (`key`). A labelled
support `z = (A, B)` is valid if `A, B ⊆ Y` are disjoint independent sets. Its
weight is

  `w_Y(z) = 2^{(|z| - 127)_+} ρ(A) ρ(B)`,
  `ρ(A) = (2/q) ∏_{v ∈ A \ {min A}} C/(D_v + 1)`, `ρ(∅) = 1`,

with `C = wC = 9784`; invalid supports have weight zero. This is the paper's
`w_Y` with `C` the release constant. `weight_inside` identifies it with the
library weight `Endpoint.Support.weight` of the induced island (whose anchor
is any row of minimal nondegree), which is what `support:entrance` uses.
-/

open Finset ColoringFiveQuarters Endpoint.External.Compression

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- Order key of the rows of `Y`: nondegree first, then a fixed index. -/
def key (Y : Finset W) (v : W) : ℕ :=
  islandNondeg G Y v * Fintype.card W + (Fintype.equivFin W v : ℕ)

/-- The minimum of a nonempty class in the key order. -/
def classMin (Y A : Finset W) (h : A.Nonempty) : W :=
  (A.exists_min_image (key G Y) h).choose

/-- The release factor `C / (D_v + 1)`. -/
def price (Y : Finset W) (v : W) : ℝ := wC / ((islandNondeg G Y v : ℝ) + 1)

/-- `ρ(A) = (2/q) ∏_{v ∈ A \ {min A}} C/(D_v+1)` and `ρ(∅) = 1`. -/
def rho (Y A : Finset W) : ℝ :=
  if h : A.Nonempty then 2 / (q : ℝ) * ∏ v ∈ A.erase (classMin G Y A h), price G Y v else 1

/-- Valid labelled supports: disjoint independent classes inside `Y`. -/
def Valid (Y : Finset W) (z : Finset W × Finset W) : Prop :=
  z.1 ⊆ Y ∧ z.2 ⊆ Y ∧ Disjoint z.1 z.2 ∧ IsIndep G z.1 ∧ IsIndep G z.2

instance (Y : Finset W) (z : Finset W × Finset W) : Decidable (Valid G Y z) := by
  unfold Valid; infer_instance

/-- The support weight `w_Y` of `eq:weight`. -/
def weight (Y : Finset W) (z : Finset W × Finset W) : ℝ :=
  if Valid G Y z then (2 : ℝ) ^ (ksize z - 127) * rho G q Y z.1 * rho G q Y z.2 else 0

variable {G q}

theorem key_injective (Y : Finset W) : Function.Injective (key G Y) := by
  intro u v h
  unfold key at h
  have hu := (Fintype.equivFin W u).isLt
  have hv := (Fintype.equivFin W v).isLt
  have h1 : ((Fintype.equivFin W u : ℕ)) = (Fintype.equivFin W v : ℕ) := by
    have := congrArg (· % Fintype.card W) h
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this
  exact (Fintype.equivFin W).injective (Fin.ext h1)

/-- A larger key has at least the same nondegree. -/
theorem nondeg_le_of_key_lt {Y : Finset W} {u v : W} (h : key G Y u < key G Y v) :
    islandNondeg G Y u ≤ islandNondeg G Y v := by
  unfold key at h
  have hu := (Fintype.equivFin W u).isLt
  have hv := (Fintype.equivFin W v).isLt
  by_contra hcd
  push Not at hcd
  have : (islandNondeg G Y v + 1) * Fintype.card W ≤ islandNondeg G Y u * Fintype.card W :=
    Nat.mul_le_mul_right _ hcd
  nlinarith

theorem classMin_spec (Y A : Finset W) (h : A.Nonempty) :
    classMin G Y A h ∈ A ∧ ∀ v ∈ A, key G Y (classMin G Y A h) ≤ key G Y v :=
  (A.exists_min_image (key G Y) h).choose_spec

theorem rho_nonneg (Y A : Finset W) : 0 ≤ rho G q Y A := by
  unfold rho; split_ifs
  · exact mul_nonneg (by positivity) (prod_nonneg fun v _ => by unfold price wC; positivity)
  · exact zero_le_one

theorem weight_nonneg (Y : Finset W) (z : Finset W × Finset W) : 0 ≤ weight G q Y z := by
  unfold weight
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (rho_nonneg _ _)) (rho_nonneg _ _)
  · exact le_rfl

@[simp] theorem weight_empty (Y : Finset W) : weight G q Y (∅, ∅) = 1 := by
  have hv : Valid G Y (∅, ∅) :=
    ⟨empty_subset _, empty_subset _, disjoint_empty_left _, by simp [IsIndep], by simp [IsIndep]⟩
  simp [weight, hv, rho, ksize]

private lemma price_nonneg (Y : Finset W) (v : W) : 0 ≤ price G Y v := by
  unfold price wC; positivity

private lemma price_lower {Y : Finset W} (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q) (v : W) :
    (2 * q : ℝ)⁻¹ ≤ price G Y v := by
  unfold price wC
  have hD : (islandNondeg G Y v : ℝ) ≤ Y.card := by
    unfold islandNondeg
    exact_mod_cast (by omega : Y.card - 1 - (G.neighborFinset v ∩ Y).card ≤ Y.card)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma rho_lower {Y : Finset W} (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q)
    (A : Finset W) : ((2 * q : ℝ)⁻¹) ^ A.card ≤ rho G q Y A := by
  unfold rho
  split_ifs with h
  · have hm := (classMin_spec (G := G) Y A h).1
    rw [← card_erase_add_one hm, pow_succ']
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hp := prod_le_prod₀ (s := A.erase (classMin G Y A h)) (f := fun _ => (2 * q : ℝ)⁻¹)
      (g := price G Y) (fun _ _ => by positivity) (fun v _ => price_lower hq hY v)
    rw [prod_const] at hp
    apply mul_le_mul _ hp (by positivity) (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

/-- Every positive weight is at least `(2q)^{-k(z)}`. -/
theorem weight_lower {Y : Finset W} (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q)
    {z : Finset W × Finset W} (hz : Valid G Y z) :
    ((2 * q : ℝ)⁻¹) ^ ksize z ≤ weight G q Y z := by
  unfold weight
  rw [if_pos hz]
  have h1 := rho_lower (G := G) hq hY z.1
  have h2 := rho_lower (G := G) hq hY z.2
  have r1 := rho_nonneg (G := G) (q := q) Y z.1
  have r2 := rho_nonneg (G := G) (q := q) Y z.2
  have hp : (1:ℝ) ≤ 2 ^ (ksize z - 127) := one_le_pow₀ (by norm_num)
  have hk : ((2 * q : ℝ)⁻¹) ^ ksize z =
      ((2 * q : ℝ)⁻¹) ^ z.1.card * ((2 * q : ℝ)⁻¹) ^ z.2.card := pow_add _ _ _
  rw [hk]
  calc ((2 * q : ℝ)⁻¹) ^ z.1.card * ((2 * q : ℝ)⁻¹) ^ z.2.card
      ≤ rho G q Y z.1 * rho G q Y z.2 := mul_le_mul h1 h2 (by positivity) r1
    _ ≤ 2 ^ (ksize z - 127) * rho G q Y z.1 * rho G q Y z.2 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg r1 r2) hp

omit [Fintype W] in
private lemma attach_filter_map' {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).map (Function.Embedding.subtype _) = S := by
  ext w
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hw; exact ⟨⟨w, hS hw⟩, hw, rfl⟩

omit [Fintype W] in
private lemma card_attach_filter' {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).card = S.card := by
  rw [← card_map (Function.Embedding.subtype _), attach_filter_map' hS]

private lemma nonneighbors_inside_card (Y : Finset W) (v : ↥Y) :
    (Endpoint.Support.nonneighbors (Order.inside G Y) v).card = islandNondeg G Y v := by
  rw [Endpoint.Support.nonneighbors_eq]
  exact nondeg_inside (G := G) v

private lemma price_inside (Y : Finset W) (v : ↥Y) :
    Endpoint.Support.price (Order.inside G Y) wC v = price G Y v := by
  unfold Endpoint.Support.price price
  rw [nonneighbors_inside_card]

private lemma nondeg_le_of_key_le {Y : Finset W} {u v : W} (h : key G Y u ≤ key G Y v) :
    islandNondeg G Y u ≤ islandNondeg G Y v := by
  rcases h.lt_or_eq with h | h
  · exact nondeg_le_of_key_lt h
  · rw [key_injective Y h]

private lemma classWeight_inside (Y A : Finset W) (hA : A ⊆ Y) :
    Endpoint.Support.classWeight (Order.inside G Y) q wC
      (Y.attach.filter fun v => (v : W) ∈ A) = rho G q Y A := by
  unfold Endpoint.Support.classWeight rho
  by_cases h : A.Nonempty
  · have h' : (Y.attach.filter fun v : ↥Y => (v : W) ∈ A).Nonempty := by
      obtain ⟨x, hx⟩ := h
      exact ⟨⟨x, hA hx⟩, by simp [hx]⟩
    rw [dif_pos h]
    split_ifs with hh
    swap
    · exact absurd h' hh
    congr 1
    have ha := Endpoint.Support.anchor_spec (Order.inside G Y) _ hh
    have hm := classMin_spec (G := G) Y A h
    set a := Endpoint.Support.anchor (Order.inside G Y) _ hh
    set m := classMin G Y A h
    have haA : (a : W) ∈ A := (mem_filter.mp ha.1).2
    have hmA' : (⟨m, hA hm.1⟩ : ↥Y) ∈ (Y.attach.filter fun v : ↥Y => (v : W) ∈ A) :=
      mem_filter.mpr ⟨mem_attach _ _, hm.1⟩
    have hD1 : islandNondeg G Y a ≤ islandNondeg G Y m := by
      have := ha.2 _ hmA'
      rwa [nonneighbors_inside_card, nonneighbors_inside_card] at this
    have hD2 : islandNondeg G Y m ≤ islandNondeg G Y a := nondeg_le_of_key_le (hm.2 _ haA)
    have hpa : price G Y a = price G Y m := by
      unfold price; rw [le_antisymm hD1 hD2]
    have hfull : ∏ w ∈ (Y.attach.filter fun v : ↥Y => (v : W) ∈ A),
        Endpoint.Support.price (Order.inside G Y) wC w = ∏ w ∈ A, price G Y w := by
      conv_rhs => rw [← attach_filter_map' hA]
      rw [prod_map]
      exact prod_congr rfl fun v _ => price_inside Y v
    have hpos : 0 < price G Y m := by unfold price wC; positivity
    have e1 := mul_prod_erase _ (Endpoint.Support.price (Order.inside G Y) wC) ha.1
    have e2 := mul_prod_erase _ (price G Y) hm.1
    have hsa : Endpoint.Support.price (Order.inside G Y) wC a = price G Y m :=
      (price_inside Y a).trans hpa
    rw [hsa] at e1
    apply mul_left_cancel₀ hpos.ne'
    rw [e2, ← hfull]
    exact e1
  · have h' : ¬ (Y.attach.filter fun v : ↥Y => (v : W) ∈ A).Nonempty := by
      rintro ⟨x, hx⟩
      exact h ⟨x, (mem_filter.mp hx).2⟩
    rw [dif_neg h]
    split_ifs with hh
    · exact absurd hh h'
    · rfl

/-- The paper's weight is the library weight of the induced island. -/
theorem weight_inside (Y : Finset W) {z : Finset W × Finset W} (h1 : z.1 ⊆ Y) (h2 : z.2 ⊆ Y) :
    weight G q Y z = Endpoint.Support.weight (Order.inside G Y) q wC
      (Y.attach.filter fun v => (v : W) ∈ z.1) (Y.attach.filter fun v => (v : W) ∈ z.2) := by
  have hind : ∀ S : Finset W, S ⊆ Y →
      (IsIndep G S ↔ IsIndep (Order.inside G Y) (Y.attach.filter fun v : ↥Y => (v : W) ∈ S)) := by
    intro S hS
    constructor
    · intro hI x hx y hy hxy
      exact hI x (mem_filter.mp hx).2 y (mem_filter.mp hy).2 (SimpleGraph.induce_adj.mp hxy)
    · intro hI x hx y hy hxy
      exact hI ⟨x, hS hx⟩ (mem_filter.mpr ⟨mem_attach _ _, hx⟩) ⟨y, hS hy⟩
        (mem_filter.mpr ⟨mem_attach _ _, hy⟩) (SimpleGraph.induce_adj.mpr hxy)
  have hdis : Disjoint z.1 z.2 ↔ Disjoint (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.1)
      (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.2) := by
    rw [disjoint_left, disjoint_left]
    constructor
    · intro hd x hx hx2
      exact hd (mem_filter.mp hx).2 (mem_filter.mp hx2).2
    · intro hd x hx hx2
      exact hd (a := ⟨x, h1 hx⟩) (by simp [hx]) (by simp [hx2])
  have hv : Valid G Y z ↔ (Disjoint (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.1)
      (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.2) ∧
      IsIndep (Order.inside G Y) (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.1) ∧
      IsIndep (Order.inside G Y) (Y.attach.filter fun v : ↥Y => (v : W) ∈ z.2)) := by
    unfold Valid
    rw [← hdis, ← hind _ h1, ← hind _ h2]
    exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  unfold weight Endpoint.Support.weight
  by_cases hz : Valid G Y z
  · rw [if_pos hz]
    split_ifs with hc
    · rw [classWeight_inside Y _ h1, classWeight_inside Y _ h2]
      calc _ = rho G q Y z.1 * rho G q Y z.2 * 2 ^ (ksize z - 127) := by ring
        _ = _ := by
          congr 3
          unfold ksize
          exact (congrArg₂ (· + ·) (card_attach_filter' h1) (card_attach_filter' h2)).symm
    · exact absurd (hv.mp hz) hc
  · rw [if_neg hz]
    split_ifs with hc
    · exact absurd (hv.mpr hc) hz
    · rfl

/-! ### Helpers for the moments -/

omit [Fintype W] in
private lemma subsets_exp' (s : Finset W) (w : W → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ t ∈ s.powerset, ∏ i ∈ t, w i ≤ Real.exp (∑ i ∈ s, w i) := by
  have h := prod_add (s := s) w (fun _ => (1 : ℝ))
  simp only [prod_const_one, mul_one] at h
  rw [← h, Real.exp_sum]
  exact prod_le_prod₀ (fun i hi => add_nonneg (hw i hi) zero_le_one)
    fun i _ => Real.add_one_le_exp (w i)

variable (G) in
/-- Possible further users of a class with minimum `m`. -/
private def cand (Y : Finset W) (m : W) : Finset W :=
  Y.filter fun v => ¬ G.Adj m v ∧ key G Y m < key G Y v

variable (G q) in
/-- The one-class moment summand `e^{u|A|} 2^{|A|} ρ(A)` on valid classes. -/
private def gfun (Y : Finset W) (u : ℝ) (A : Finset W) : ℝ :=
  if A ⊆ Y ∧ IsIndep G A then Real.exp (u * A.card) * 2 ^ A.card * rho G q Y A else 0

variable (G q) in
/-- The summand of a class `insert m E` with minimum `m`. -/
private def hE (Y : Finset W) (u : ℝ) (E : Finset W) : ℝ :=
  2 * Real.exp u * (2 / q) * ∏ w ∈ E, (2 * Real.exp u * price G Y w)

private lemma gfun_nonneg (Y : Finset W) (u : ℝ) (A : Finset W) : 0 ≤ gfun G q Y u A := by
  unfold gfun
  split_ifs
  · exact mul_nonneg (by positivity) (rho_nonneg _ _)
  · exact le_rfl

private lemma hE_nonneg (Y : Finset W) (u : ℝ) (E : Finset W) : 0 ≤ hE G q Y u E := by
  unfold hE price wC; positivity

private lemma gfun_empty (Y : Finset W) (u : ℝ) : gfun G q Y u ∅ = 1 := by
  unfold gfun
  rw [if_pos ⟨empty_subset _, by simp [IsIndep]⟩]
  simp [rho]

private lemma card_nonnbr {Y : Finset W} {m : W} (hm : m ∈ Y) :
    ((Y.erase m) \ (G.neighborFinset m ∩ Y)).card = islandNondeg G Y m := by
  have hsub : G.neighborFinset m ∩ Y ⊆ Y.erase m := by
    intro w hw
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
  rw [card_sdiff_of_subset hsub, card_erase_of_mem hm]
  rfl

private lemma nondeg_mul_price (Y : Finset W) (v : W) :
    (islandNondeg G Y v : ℝ) * price G Y v ≤ wC := by
  unfold price
  have hD : (0:ℝ) ≤ islandNondeg G Y v := by positivity
  have hC : (0:ℝ) ≤ wC := by unfold wC; norm_num
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

private lemma price_anti {Y : Finset W} {u v : W} (h : islandNondeg G Y u ≤ islandNondeg G Y v) :
    price G Y v ≤ price G Y u := by
  unfold price
  apply div_le_div_of_nonneg_left (by unfold wC; norm_num) (by positivity)
  have : (islandNondeg G Y u : ℝ) ≤ islandNondeg G Y v := by exact_mod_cast h
  linarith

private lemma cand_sum {Y : Finset W} {m : W} (hm : m ∈ Y) :
    ∑ v ∈ cand G Y m, price G Y v ≤ wC := by
  have hsub : cand G Y m ⊆ (Y.erase m) \ (G.neighborFinset m ∩ Y) := by
    intro v hv
    simp only [cand, mem_filter] at hv
    simp only [mem_sdiff, mem_erase, mem_inter, SimpleGraph.mem_neighborFinset]
    refine ⟨⟨?_, hv.1⟩, fun h => hv.2.1 h.1⟩
    rintro rfl; exact lt_irrefl _ hv.2.2
  have hc := card_le_card hsub
  rw [card_nonnbr hm] at hc
  calc ∑ v ∈ cand G Y m, price G Y v ≤ ∑ _v ∈ cand G Y m, price G Y m :=
        sum_le_sum fun v hv => price_anti (nondeg_le_of_key_lt (mem_filter.mp hv).2.2)
    _ = (cand G Y m).card * price G Y m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ islandNondeg G Y m * price G Y m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (price_nonneg _ _)
    _ ≤ wC := nondeg_mul_price Y m

private lemma hit_count (Y : Finset W) (v : W) :
    ((Y.filter fun m => v ∈ cand G Y m).card : ℝ) * price G Y v ≤ wC := by
  by_cases hv : v ∈ Y
  · have hsub : Y.filter (fun m => v ∈ cand G Y m) ⊆ (Y.erase v) \ (G.neighborFinset v ∩ Y) := by
      intro m hm
      rw [mem_filter] at hm
      obtain ⟨hmY, hc⟩ := hm
      simp only [cand, mem_filter] at hc
      simp only [mem_sdiff, mem_erase, mem_inter, SimpleGraph.mem_neighborFinset]
      refine ⟨⟨?_, hmY⟩, fun h => hc.2.1 h.1.symm⟩
      rintro rfl; exact lt_irrefl _ hc.2.2
    have hc := card_le_card hsub
    rw [card_nonnbr hv] at hc
    calc _ ≤ (islandNondeg G Y v : ℝ) * price G Y v :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (price_nonneg _ _)
      _ ≤ wC := nondeg_mul_price Y v
  · have : Y.filter (fun m => v ∈ cand G Y m) = ∅ := by
      refine filter_false_of_mem fun m _ hc => hv (mem_filter.mp hc).1
    rw [this, card_empty, Nat.cast_zero, zero_mul]
    unfold wC; norm_num

private lemma powerset_bound (Y : Finset W) (u : ℝ) {m : W} (hm : m ∈ Y) {s : Finset W}
    (hs : s ⊆ cand G Y m) :
    ∑ E ∈ s.powerset, ∏ w ∈ E, (2 * Real.exp u * price G Y w) ≤
      Real.exp (2 * Real.exp u * wC) := by
  have hx : ∀ w, 0 ≤ 2 * Real.exp u * price G Y w :=
    fun w => mul_nonneg (by positivity) (price_nonneg _ _)
  refine (subsets_exp' _ _ fun w _ => hx w).trans (Real.exp_le_exp.mpr ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (cand_sum (G := G) hm)) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hs fun w _ _ => price_nonneg _ _

/-- The decomposition of a valid nonempty class at its minimum. -/
private lemma gfun_eq (Y : Finset W) (u : ℝ) {A : Finset W} (hA : A.Nonempty) (hY : A ⊆ Y)
    (hI : IsIndep G A) :
    classMin G Y A hA ∈ Y ∧ A.erase (classMin G Y A hA) ⊆ cand G Y (classMin G Y A hA) ∧
      gfun G q Y u A = hE G q Y u (A.erase (classMin G Y A hA)) := by
  obtain ⟨hm, hmin⟩ := classMin_spec (G := G) Y A hA
  refine ⟨hY hm, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwm, hwA⟩ := mem_erase.mp hw
    simp only [cand, mem_filter]
    refine ⟨hY hwA, hI _ hm w hwA, ?_⟩
    exact lt_of_le_of_ne (hmin w hwA) (fun h => hwm (key_injective Y h).symm)
  · unfold gfun hE rho
    rw [if_pos ⟨hY, hI⟩, dif_pos hA]
    have hc := card_erase_add_one hm
    rw [← hc, prod_mul_distrib, prod_const]
    set n := (A.erase (classMin G Y A hA)).card
    have he : Real.exp (u * ((n + 1 : ℕ) : ℝ)) = Real.exp u ^ n * Real.exp u := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    rw [he]
    ring

/-- The class sum, weighted by a nonnegative function of the class. -/
private lemma class_sum (Y : Finset W) (u : ℝ) (φ : Finset W → ℝ) (hφ : ∀ A, 0 ≤ φ A) :
    ∑ A : Finset W, φ A * gfun G q Y u A ≤
      φ ∅ + ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset, φ (insert m E) * hE G q Y u E := by
  have ht : ∀ (A : Finset W) (m : W) (E : Finset W),
      0 ≤ (if A = insert m E then φ (insert m E) * hE G q Y u E else 0) := by
    intro A m E
    split_ifs
    · exact mul_nonneg (hφ _) (hE_nonneg _ _ _)
    · exact le_rfl
  have key : ∀ A : Finset W, φ A * gfun G q Y u A ≤
      (if A = ∅ then φ ∅ else 0) + ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset,
        (if A = insert m E then φ (insert m E) * hE G q Y u E else 0) := by
    intro A
    have hS : 0 ≤ ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset,
        (if A = insert m E then φ (insert m E) * hE G q Y u E else 0) :=
      sum_nonneg fun m _ => sum_nonneg fun E _ => ht A m E
    by_cases hA0 : A = ∅
    · subst hA0
      rw [if_pos rfl, gfun_empty, mul_one]
      exact le_add_of_nonneg_right hS
    · rw [if_neg hA0, zero_add]
      have hA : A.Nonempty := nonempty_iff_ne_empty.mpr hA0
      by_cases hv : A ⊆ Y ∧ IsIndep G A
      · obtain ⟨hmY, hsub, heq⟩ := gfun_eq (G := G) (q := q) Y u hA hv.1 hv.2
        have hins : insert (classMin G Y A hA) (A.erase (classMin G Y A hA)) = A :=
          insert_erase (classMin_spec Y A hA).1
        rw [heq]
        refine le_trans ?_ (single_le_sum (fun m _ => sum_nonneg fun E _ => ht A m E) hmY)
        refine le_trans ?_ (single_le_sum (fun E _ => ht A _ E) (mem_powerset.mpr hsub))
        rw [if_pos hins.symm, hins]
      · unfold gfun; rw [if_neg hv, mul_zero]; exact hS
  calc ∑ A : Finset W, φ A * gfun G q Y u A
      ≤ ∑ A : Finset W, ((if A = ∅ then φ ∅ else 0) + ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset,
        (if A = insert m E then φ (insert m E) * hE G q Y u E else 0)) :=
        sum_le_sum fun A _ => key A
    _ = φ ∅ + ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset, φ (insert m E) * hE G q Y u E := by
      rw [sum_add_distrib]
      congr 1
      · simp
      · rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun E _ => ?_
        simp

private lemma class_total (Y : Finset W) (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q) (u : ℝ) :
    ∑ A : Finset W, gfun G q Y u A ≤ 1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * wC) := by
  have h := class_sum (G := G) (q := q) Y u (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at h
  refine h.trans (add_le_add (le_refl 1) ?_)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  calc ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset, hE G q Y u E
      ≤ ∑ _m ∈ Y, 2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) := by
        refine sum_le_sum fun m hm => ?_
        unfold hE
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (powerset_bound Y u hm subset_rfl) (by positivity)
    _ = Y.card * (2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * q) * (2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC)) :=
        mul_le_mul_of_nonneg_right hY (by positivity)
    _ = 8 * Real.exp u * Real.exp (2 * Real.exp u * wC) := by field_simp; ring

private lemma hit_m (Y : Finset W) (u : ℝ) (v m : W) (hm : m ∈ Y) :
    ∑ E ∈ (cand G Y m).powerset, (if v ∈ insert m E then (1:ℝ) else 0) * hE G q Y u E ≤
      2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) *
        ((if m = v then 1 else 0) +
          (if v ∈ cand G Y m then 2 * Real.exp u * price G Y v else 0)) := by
  have hx : ∀ w, 0 ≤ 2 * Real.exp u * price G Y w :=
    fun w => mul_nonneg (by positivity) (price_nonneg _ _)
  have hc : (0:ℝ) ≤ 2 * Real.exp u * (2 / q) := by positivity
  by_cases hmv : m = v
  · subst hmv
    have hnc : m ∉ cand G Y m := fun h => lt_irrefl _ (mem_filter.mp h).2.2
    rw [if_pos rfl, if_neg hnc, add_zero, mul_one]
    calc ∑ E ∈ (cand G Y m).powerset, (if m ∈ insert m E then (1:ℝ) else 0) * hE G q Y u E
        = 2 * Real.exp u * (2 / q) *
            ∑ E ∈ (cand G Y m).powerset, ∏ w ∈ E, (2 * Real.exp u * price G Y w) := by
          rw [mul_sum]; refine sum_congr rfl fun E _ => ?_
          rw [if_pos (mem_insert_self m E), one_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (powerset_bound Y u hm subset_rfl) hc
  · rw [if_neg hmv, zero_add]
    by_cases hvc : v ∈ cand G Y m
    · rw [if_pos hvc]
      have hpb := powerset_bound (G := G) Y u hm (erase_subset v (cand G Y m))
      conv_lhs => rw [← insert_erase hvc]
      rw [sum_powerset_insert (notMem_erase v _)]
      have h1 : ∑ t ∈ ((cand G Y m).erase v).powerset,
          (if v ∈ insert m t then (1:ℝ) else 0) * hE G q Y u t = 0 := by
        refine sum_eq_zero fun t ht => ?_
        have : v ∉ insert m t := by
          rw [mem_insert, not_or]
          exact ⟨Ne.symm hmv, fun h => (notMem_erase v _) (mem_powerset.mp ht h)⟩
        rw [if_neg this, zero_mul]
      rw [h1, zero_add]
      calc ∑ t ∈ ((cand G Y m).erase v).powerset,
            (if v ∈ insert m (insert v t) then (1:ℝ) else 0) * hE G q Y u (insert v t)
          = 2 * Real.exp u * (2 / q) * (2 * Real.exp u * price G Y v) *
              ∑ t ∈ ((cand G Y m).erase v).powerset,
                ∏ w ∈ t, (2 * Real.exp u * price G Y w) := by
            rw [mul_sum]; refine sum_congr rfl fun t ht => ?_
            have hvt : v ∉ t := fun h => (notMem_erase v _) (mem_powerset.mp ht h)
            rw [if_pos (mem_insert_of_mem (mem_insert_self v t)), one_mul]
            unfold hE; rw [prod_insert hvt]; ring
        _ ≤ 2 * Real.exp u * (2 / q) * (2 * Real.exp u * price G Y v) *
              Real.exp (2 * Real.exp u * wC) :=
            mul_le_mul_of_nonneg_left hpb (mul_nonneg hc (hx v))
        _ = _ := by ring
    · rw [if_neg hvc, mul_zero]
      refine le_of_eq (sum_eq_zero fun E hE' => ?_)
      have : v ∉ insert m E := by
        rw [mem_insert, not_or]
        exact ⟨Ne.symm hmv, fun h => hvc (mem_powerset.mp hE' h)⟩
      rw [if_neg this, zero_mul]

private lemma class_hit (Y : Finset W) (u : ℝ) (v : W) :
    ∑ A : Finset W with v ∈ A, gfun G q Y u A ≤
      2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) * (1 + 2 * Real.exp u * wC) := by
  have h := class_sum (G := G) (q := q) Y u (fun A => if v ∈ A then 1 else 0)
    (fun A => by split_ifs <;> norm_num)
  simp only [notMem_empty, ↓reduceIte, zero_add] at h
  rw [sum_filter]
  have h' : ∑ A : Finset W, (if v ∈ A then gfun G q Y u A else 0) =
      ∑ A : Finset W, (if v ∈ A then (1:ℝ) else 0) * gfun G q Y u A :=
    sum_congr rfl fun A _ => by split_ifs <;> simp
  rw [h']
  refine h.trans ?_
  have hK : (0:ℝ) ≤ 2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) := by positivity
  calc ∑ m ∈ Y, ∑ E ∈ (cand G Y m).powerset,
        (if v ∈ insert m E then (1:ℝ) else 0) * hE G q Y u E
      ≤ ∑ m ∈ Y, 2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) *
          ((if m = v then 1 else 0) +
            (if v ∈ cand G Y m then 2 * Real.exp u * price G Y v else 0)) :=
        sum_le_sum fun m hm => hit_m Y u v m hm
    _ = 2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) *
          (∑ m ∈ Y, (if m = v then (1:ℝ) else 0) +
            ∑ m ∈ Y, (if v ∈ cand G Y m then 2 * Real.exp u * price G Y v else 0)) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * Real.exp u * (2 / q) * Real.exp (2 * Real.exp u * wC) * (1 + 2 * Real.exp u * wC) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add
        · rw [sum_ite_eq']; split_ifs <;> norm_num
        · rw [← sum_filter, sum_const, nsmul_eq_mul]
          have := hit_count (G := G) Y v
          calc _ = 2 * Real.exp u *
                (((Y.filter fun m => v ∈ cand G Y m).card : ℝ) * price G Y v) := by ring
            _ ≤ 2 * Real.exp u * wC := mul_le_mul_of_nonneg_left this (by positivity)

private lemma term_le (Y : Finset W) (u : ℝ) (z : Finset W × Finset W) :
    Real.exp (u * ksize z) * weight G q Y z ≤ gfun G q Y u z.1 * gfun G q Y u z.2 := by
  unfold weight
  split_ifs with hz
  · obtain ⟨h1, h2, -, i1, i2⟩ := hz
    unfold gfun
    rw [if_pos ⟨h1, i1⟩, if_pos ⟨h2, i2⟩]
    have hk : (2:ℝ) ^ (ksize z - 127) ≤ 2 ^ z.1.card * 2 ^ z.2.card := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold ksize; omega)
    have he : Real.exp (u * ksize z) = Real.exp (u * z.1.card) * Real.exp (u * z.2.card) := by
      rw [← Real.exp_add]; unfold ksize; push_cast; ring_nf
    rw [he]
    have r1 := rho_nonneg (G := G) (q := q) Y z.1
    have r2 := rho_nonneg (G := G) (q := q) Y z.2
    have e1 := Real.exp_pos (u * z.1.card)
    have e2 := Real.exp_pos (u * z.2.card)
    calc Real.exp (u * z.1.card) * Real.exp (u * z.2.card) *
          ((2:ℝ) ^ (ksize z - 127) * rho G q Y z.1 * rho G q Y z.2)
        = (Real.exp (u * z.1.card) * Real.exp (u * z.2.card) * (rho G q Y z.1 * rho G q Y z.2)) *
            (2:ℝ) ^ (ksize z - 127) := by ring
      _ ≤ (Real.exp (u * z.1.card) * Real.exp (u * z.2.card) * (rho G q Y z.1 * rho G q Y z.2)) *
            (2 ^ z.1.card * 2 ^ z.2.card) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg e1.le e2.le) (mul_nonneg r1 r2))
      _ = _ := by ring
  · rw [mul_zero]; exact mul_nonneg (gfun_nonneg _ _ _) (gfun_nonneg _ _ _)

/-- `eq:moment`, total form: `Σ_z e^{u|z|} w_Y(z) ≤ B_u`. -/
theorem moment (Y : Finset W) (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q) (u : ℝ) :
    ∑ z : Finset W × Finset W, Real.exp (u * ksize z) * weight G q Y z ≤ momentB u := by
  have hS := class_total (G := G) Y hq hY u
  have hg : 0 ≤ ∑ A : Finset W, gfun G q Y u A := sum_nonneg fun A _ => gfun_nonneg _ _ _
  have hT : 0 ≤ 8 * Real.exp u * Real.exp (2 * Real.exp u * wC) := by positivity
  have ha : 0 ≤ 2 * Real.exp u * wC := by unfold wC; positivity
  calc ∑ z : Finset W × Finset W, Real.exp (u * ksize z) * weight G q Y z
      ≤ ∑ z : Finset W × Finset W, gfun G q Y u z.1 * gfun G q Y u z.2 :=
        sum_le_sum fun z _ => term_le Y u z
    _ = (∑ A : Finset W, gfun G q Y u A) * ∑ B : Finset W, gfun G q Y u B := by
        rw [Fintype.sum_prod_type, sum_mul_sum]
    _ ≤ (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * wC)) *
          (1 + 8 * Real.exp u * Real.exp (2 * Real.exp u * wC)) :=
        mul_le_mul hS hS hg (by positivity)
    _ ≤ momentB u := by
        unfold momentB
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 8 * Real.exp u * Real.exp (2 * Real.exp u * wC) ≤
            8 * Real.exp u * Real.exp (2 * Real.exp u * wC) * (1 + 2 * Real.exp u * wC) :=
          le_mul_of_one_le_right hT (by linarith)
        linarith

/-- `eq:moment`, specified row: `Σ_{z ∋ v} e^{u|z|} w_Y(z) ≤ B_u / q`. -/
theorem moment_hit (Y : Finset W) (hq : 0 < q) (hY : (Y.card : ℝ) ≤ 2 * q) (u : ℝ) (v : W) :
    ∑ z : Finset W × Finset W with v ∈ z.1 ∪ z.2, Real.exp (u * ksize z) * weight G q Y z ≤
      momentB u / q := by
  have hS := class_total (G := G) Y hq hY u
  have hH := class_hit (G := G) (q := q) Y u v
  have hg : 0 ≤ ∑ A : Finset W, gfun G q Y u A := sum_nonneg fun A _ => gfun_nonneg _ _ _
  have hh : 0 ≤ ∑ A : Finset W with v ∈ A, gfun G q Y u A :=
    sum_nonneg fun A _ => gfun_nonneg _ _ _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha : 0 ≤ 2 * Real.exp u * wC := by unfold wC; positivity
  have step : ∑ z : Finset W × Finset W with v ∈ z.1 ∪ z.2,
      Real.exp (u * ksize z) * weight G q Y z ≤
      (∑ A : Finset W with v ∈ A, gfun G q Y u A) * (∑ B : Finset W, gfun G q Y u B) +
      (∑ A : Finset W, gfun G q Y u A) * (∑ B : Finset W with v ∈ B, gfun G q Y u B) := by
    calc ∑ z : Finset W × Finset W with v ∈ z.1 ∪ z.2, Real.exp (u * ksize z) * weight G q Y z
        ≤ ∑ z : Finset W × Finset W with v ∈ z.1 ∪ z.2, gfun G q Y u z.1 * gfun G q Y u z.2 :=
          sum_le_sum fun z _ => term_le Y u z
      _ = ∑ z : Finset W × Finset W,
            (if v ∈ z.1 ∪ z.2 then gfun G q Y u z.1 * gfun G q Y u z.2 else 0) := sum_filter _ _
      _ ≤ ∑ z : Finset W × Finset W,
            ((if v ∈ z.1 then gfun G q Y u z.1 else 0) * gfun G q Y u z.2 +
              gfun G q Y u z.1 * (if v ∈ z.2 then gfun G q Y u z.2 else 0)) := by
          refine sum_le_sum fun z _ => ?_
          have g1 := gfun_nonneg (G := G) (q := q) Y u z.1
          have g2 := gfun_nonneg (G := G) (q := q) Y u z.2
          by_cases hv1 : v ∈ z.1
          · rw [if_pos (mem_union_left _ hv1), if_pos hv1]
            have : 0 ≤ gfun G q Y u z.1 * (if v ∈ z.2 then gfun G q Y u z.2 else 0) := by
              split_ifs
              · exact mul_nonneg g1 g2
              · rw [mul_zero]
            linarith
          · rw [if_neg hv1, zero_mul, zero_add]
            by_cases hv2 : v ∈ z.2
            · rw [if_pos (mem_union_right _ hv2), if_pos hv2]
            · rw [if_neg (by rw [mem_union, not_or]; exact ⟨hv1, hv2⟩), if_neg hv2, mul_zero]
      _ = _ := by
          rw [Fintype.sum_prod_type, sum_filter, sum_mul_sum, sum_mul_sum,
            ← sum_add_distrib]
          refine sum_congr rfl fun A _ => ?_
          rw [← sum_add_distrib]
  refine step.trans ?_
  set S := ∑ A : Finset W, gfun G q Y u A
  set H := ∑ A : Finset W with v ∈ A, gfun G q Y u A
  set E := Real.exp (2 * Real.exp u * wC)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hH' : H ≤ (8 * Real.exp u * E * (1 + 2 * Real.exp u * wC)) / 2 / q := by
    refine hH.trans (le_of_eq ?_)
    field_simp
    ring
  have hT : 0 ≤ 8 * Real.exp u * E * (1 + 2 * Real.exp u * wC) := by positivity
  calc H * S + S * H = 2 * H * S := by ring
    _ ≤ 2 * ((8 * Real.exp u * E * (1 + 2 * Real.exp u * wC)) / 2 / q) *
          (1 + 8 * Real.exp u * E) := by
        apply mul_le_mul (by linarith) hS hg (by positivity)
    _ = (8 * Real.exp u * E * (1 + 2 * Real.exp u * wC)) * (1 + 8 * Real.exp u * E) / q := by
        field_simp
    _ ≤ (1 + 8 * Real.exp u * E * (1 + 2 * Real.exp u * wC)) * (1 + 8 * Real.exp u * E) / q := by
        apply div_le_div_of_nonneg_right _ hq'.le
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = momentB u / q := by
        unfold momentB
        ring

end

end Endpoint.External.JointSupport
