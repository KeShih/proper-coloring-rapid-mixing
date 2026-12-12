import Endpoint.ReportLaw

/-! # Likelihood of a fixed report history at the opposite lift

Each changed slot accounts for at most one additional legal color. Summing
over the distinct erased centers charges a changed vertex at most its
original degree. The report tests may have arbitrarily many positives.
-/

namespace Endpoint.Routing

open Finset Reports ReportLaw
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype C] [DecidableEq C] [DecidableEq V]

omit [DecidableEq V] in
private lemma mem_palette (s : Finset V) (x : V → Option C) (c : C) :
    c ∈ legal s x ↔ ∀ v ∈ s, x v ≠ some c := by
  simp [legal, holders, card_eq_zero, eq_empty_iff_forall_notMem]

/-- Changing a set of slots can add at most one legal color per changed slot. -/
lemma legal_le_changed (s D : Finset V) (x y : V → Option C)
    (h : ∀ v ∈ s, v ∉ D → x v = y v) :
    (legal s y).card ≤ (legal s x).card + (s ∩ D).card := by
  let B := legal s y \ legal s x
  have him : B.image some ⊆ (s ∩ D).image x := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    obtain ⟨hy, hx⟩ := mem_sdiff.mp hc
    rw [mem_palette] at hx hy
    push Not at hx
    obtain ⟨v, hv, hvx⟩ := hx
    have hd : v ∈ D := by
      by_contra hn
      exact hy v hv ((h v hv hn).symm.trans hvx)
    exact mem_image.mpr ⟨v, mem_inter.mpr ⟨hv, hd⟩, hvx⟩
  have hc := (card_le_card him).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective C)] at hc
  have hs : legal s y ⊆ legal s x ∪ B := by
    intro c hcy
    by_cases hx : c ∈ legal s x
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hcy, hx⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a fixed history, virtual slots are functions only of its record. -/
def readSlots (past : V → Finset V) (virtual : V → V → Option C)
    (x : V → C) (i v : V) : Option C :=
  if v ∈ past i then virtual i v else some (x v)

lemma incidence_sum (S D : Finset V) {q : ℝ} (hdeg : ∀ v, (G.degree v : ℝ) ≤ q) :
    ∑ i ∈ S, ((G.neighborFinset i ∩ D).card : ℝ) ≤ (D.card : ℝ) * q := by
  have hf (i : V) : (G.neighborFinset i ∩ D) = D.filter (fun v => G.Adj v i) := by
    ext v
    simp only [mem_inter, mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂, h₁.symm⟩, fun ⟨h₁,h₂⟩ => ⟨h₂.symm, h₁⟩⟩
  simp_rw [hf, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ D, q := by
      refine sum_le_sum fun v _ => ?_
      have hsub : S.filter (fun i => G.Adj v i) ⊆ G.neighborFinset v :=
        fun i hi => by simpa using (mem_filter.mp hi).2
      have hc := card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      refine le_trans ?_ (hdeg v)
      simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        using (Nat.cast_le (α := ℝ)).mpr hc
    _ = _ := by simp

private lemma one_ratio {p p' x y b k : ℝ}
    (hp : 0 ≤ p) (hpp : p ≤ p') (hb : 0 < b) (hx : b ≤ x)
    (hy : 0 < y) (hk : 0 ≤ k) (hmove : y ≤ x + k) :
    p / x ≤ p' / y * Real.exp (k / b) := by
  have hx' := hb.trans_le hx
  calc
    _ ≤ p' / x := div_le_div_of_nonneg_right hpp hx'.le
    _ = p' / y * (y / x) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (hp.trans hpp) hy.le)
      calc
        _ ≤ (x + k) / x := div_le_div_of_nonneg_right hmove hx'.le
        _ = k / x + 1 := by rw [add_div, div_self hx'.ne', add_comm]
        _ ≤ k / b + 1 := add_le_add_left (div_le_div_of_nonneg_left hk hb hx) _
        _ ≤ _ := Real.add_one_le_exp _

/-- The report-dependent part of the likelihood of a fixed history.
Order probabilities and probabilities for choosing the true pins are
common factors at the two endpoints. -/
def likelihood (S : Finset V) (past : V → Finset V) (virtual : V → V → Option C)
    (report : V → Index V C) (x : V → C) : ℝ :=
  ∏ i ∈ S, mass (G.neighborFinset i) (readSlots past virtual x i) (report i) /
    ((legal (G.neighborFinset i) (readSlots past virtual x i)).card : ℝ)

/-- Identify the likelihood with the already normalized report kernels
on the actual residual graphs, once the real and virtual slots are read. -/
theorem likelihood_eq_chances (S : Finset V) (past : V → Finset V)
    (virtual : V → V → Option C) (report : V → Index V C) (x : V → C)
    (res : V → SimpleGraph V) [∀ i, DecidableRel (res i).Adj]
    (lists : V → V → Finset C) (state : V → V → C)
    (hsub : ∀ i ∈ S, (res i).neighborFinset i ⊆ G.neighborFinset i)
    (hl : ∀ i ∈ S, lists i i =
      legal (G.neighborFinset i \ (res i).neighborFinset i) (virtual i))
    (hr : ∀ i ∈ S, slots (virtual i) (res i) i (state i) = readSlots past virtual x i) :
    likelihood G S past virtual report x =
      ∏ i ∈ S, chance (G.neighborFinset i) (virtual i) (res i) (lists i) i
        (report i) (state i) := by
  refine prod_congr rfl fun i hi => ?_
  rw [chance_eq, ColoringFiveQuarters.availCard,
    avail_eq _ _ _ _ _ (hsub i hi) (hl i hi), hr i hi]

omit [Fintype V] [Fintype C] in
/-- A modified live site is not positively prescribed and avoids the
color of any negative test. A virtual site reads the same recorded value. -/
lemma tests_preserved (i : V) (D : Finset V) (past : V → Finset V)
    (virtual : V → V → Option C) (r : Index V C) (x y : V → C)
    (hchanged : ∀ v ∉ D, x v = y v)
    (hpos : ∀ v ∈ D, v ∉ past i → ∀ c, tests r v ≠ .require c)
    (hneg : ∀ v ∈ D, v ∉ past i → tests r v ≠ .forbid (y v))
    (hpass : ∀ v, (tests r v).check (readSlots past virtual x i v) = true) :
    ∀ v, (tests r v).check (readSlots past virtual y i v) = true := by
  intro v
  specialize hpass v
  by_cases hp : v ∈ past i
  · simpa [readSlots, hp] using hpass
  by_cases hd : v ∈ D
  · simp only [readSlots, if_neg hp] at hpass ⊢
    cases ht : tests r v with
    | any => rfl
    | empty => simp [ht, Erasure.Test.check] at hpass
    | require c => exact (hpos v hd hp c ht).elim
    | forbid c =>
      have hne : y v ≠ c := fun he => hneg v hd hp (by rw [he, ht])
      simp [Erasure.Test.check, hne]
  · simpa [readSlots, hchanged v hd] using hpass

private lemma mass_nonneg (s : Finset V) (x : V → Option C) (y : Index V C) :
    0 ≤ mass s x y := by
  unfold mass
  split
  · exact weight_nonneg _ _
  · exact le_rfl

lemma readSlots_floor (i : V) (past : V → Finset V) (virtual : V → V → Option C)
    (x : V → C) {b : ℝ}
    (hfloor : 2 * b ≤ ((legal (G.neighborFinset i) (fun v => some (x v))).card : ℝ))
    (hcap : ((G.neighborFinset i ∩ past i).card : ℝ) ≤ b) :
    b ≤ ((legal (G.neighborFinset i) (readSlots past virtual x i)).card : ℝ) := by
  have hc := legal_le_changed (G.neighborFinset i) (past i) (readSlots past virtual x i)
    (fun v => some (x v)) (fun v _ hv => by simp [readSlots, hv])
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc'
  linarith

/-- Equation (67), in multiplicative form to allow a zero likelihood.
The tests need only be preserved from the first lift to the second.
The original palette lower bound and the cap refer to the first lift. -/
theorem likelihood_le (S D : Finset V) (past : V → Finset V)
    (virtual : V → V → Option C) (report : V → Index V C) (x y : V → C)
    {q a : ℝ} (ha : 0 < a) (hq : 0 < q) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q)
    (hspare : ∀ i ∈ S, G.degree i < Fintype.card C)
    (hfloor : ∀ i ∈ S,
      2 * (a * q) ≤ ((legal (G.neighborFinset i) (fun v => some (x v))).card : ℝ))
    (hcap : ∀ i ∈ S, ((G.neighborFinset i ∩ past i).card : ℝ) ≤ a * q)
    (hchanged : ∀ v ∉ D, x v = y v)
    (hpass : ∀ i ∈ S,
      (∀ v, (tests (report i) v).check (readSlots past virtual x i v) = true) →
      (∀ v, (tests (report i) v).check (readSlots past virtual y i v) = true)) :
    likelihood G S past virtual report x ≤
      likelihood G S past virtual report y * Real.exp (D.card / a) := by
  let p := fun (z : V → C) i =>
    mass (G.neighborFinset i) (readSlots past virtual z i) (report i) /
      ((legal (G.neighborFinset i) (readSlots past virtual z i)).card : ℝ)
  let k := fun i => ((G.neighborFinset i ∩ D).card : ℝ)
  have hp (z : V → C) (i : V) : 0 ≤ p z i :=
    div_nonneg (mass_nonneg _ _ _) (Nat.cast_nonneg _)
  have hstep (i : V) (hi : i ∈ S) :
      p x i ≤ p y i * Real.exp (k i / (a * q)) := by
    have hmove := legal_le_changed (G.neighborFinset i) D (readSlots past virtual x i)
      (readSlots past virtual y i) (fun v _ hv => by simp [readSlots, hchanged v hv])
    refine one_ratio (mass_nonneg _ _ _) ?_ (mul_pos ha hq)
      (readSlots_floor G i past virtual x (hfloor i hi) (hcap i hi))
      ?_ (Nat.cast_nonneg _) ?_
    · unfold mass
      split
      · rename_i h
        rw [if_pos (hpass _ hi h)]
      · split
        · exact weight_nonneg _ _
        · exact le_rfl
    · have hd : (G.neighborFinset i).card < Fintype.card C := by
        simpa using hspare i hi
      rw [Nat.cast_pos, legal_count _ _ hd.le]
      exact lt_of_lt_of_le (Nat.sub_pos_of_lt hd)
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hmove
  have he : ∑ i ∈ S, k i / (a * q) ≤ D.card / a := by
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (incidence_sum G S D hdeg) (mul_pos ha hq).le).trans_eq ?_
    field_simp
  calc
    _ ≤ ∏ i ∈ S, (p y i * Real.exp (k i / (a * q))) :=
      prod_le_prod₀ (fun i _ => hp x i) hstep
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (prod_nonneg fun i _ => hp y i)

end

end Endpoint.Routing
