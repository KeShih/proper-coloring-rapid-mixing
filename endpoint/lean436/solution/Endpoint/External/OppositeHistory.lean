import Endpoint.External.OppositeLegal

/-! # The history at the opposite lift and the likelihood ratio `route:ratio`

The same history occurs from `X†`. Every report test that passed at `x`
passes at `X†`, provided the changed live sites (the tree and the boundary)
carry no positive prescription and their new colours avoid the negative tests
(`opposite_tests`). Only the denominators of the report probabilities change,
by at most one per changed neighbour, which gives `route:ratio`
(`route_ratio`): the likelihood at `x` is at most the likelihood at `X†`
times `exp(|T ∪ B_T| / a)`. The opposite preimages of a fixed `X†` cost at
most `exp(4 l / a)` (`opposite_preimages`).
-/

open Finset ColoringFiveQuarters Endpoint.ReportLaw

namespace Endpoint.External.Route

variable {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

omit [Fintype W] in
/-- Off the tree and the boundary, the opposite lift agrees with `x`. -/
private lemma opposite_changed_aux {a b : C} {T : Finset W} {l : List W} {c x : W → C} :
    ∀ v ∉ T ∪ l.toFinset, x v = opposite a b T l c x v := by
  intro v hv
  rw [mem_union, not_or] at hv
  simp [opposite, cleared, pairFlip, overwrite, hv.1, hv.2]

/-- Preservation of the history: every test passed at `x` is passed at `X†`. -/
theorem opposite_tests {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) (i : W) (past : W → Finset W)
    (virtual : W → W → Option C) (r : Index W C)
    (hpos : ∀ v ∈ T ∪ l.toFinset, v ∉ past i → ∀ e, tests r v ≠ .require e)
    (hnegT : ∀ v ∈ T, v ∉ past i → tests r v ≠ .forbid (Equiv.swap a b (x v)))
    (hnegB : ∀ v ∈ l.toFinset, v ∉ past i → tests r v ≠ .forbid (c v))
    (hpass : ∀ v, (tests r v).check (Routing.readSlots past virtual x i v) = true) :
    ∀ v, (tests r v).check
      (Routing.readSlots past virtual (opposite a b T l c x) i v) = true := by
  refine Routing.tests_preserved i (T ∪ l.toFinset) past virtual r x _
    opposite_changed_aux hpos ?_ hpass
  intro v hv hp
  by_cases hT : v ∈ T
  · rw [opposite_on_tree h hT]
    exact hnegT v hT hp
  · have hl : v ∈ l.toFinset := (mem_union.mp hv).resolve_left hT
    rw [opposite_on_boundary h (List.mem_toFinset.mp hl)]
    exact hnegB v hl hp

omit [Fintype W] in
/-- The opposite lift changes only the tree and the boundary. -/
theorem opposite_changed {a b : C} {T : Finset W} {l : List W} {c x : W → C} :
    ∀ v ∉ T ∪ l.toFinset, x v = opposite a b T l c x v := by
  exact opposite_changed_aux

/-- Equation `route:ratio`: the report-dependent likelihood of the history at
`x` is at most its likelihood at `X†` times `exp(|T ∪ B_T| / a)`. The old
palette floor `2 a q` and the cap `a q` on previously erased neighbours refer
to the first lift. -/
theorem route_ratio [Fintype C] {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) (S : Finset W) (past : W → Finset W)
    (virtual : W → W → Option C) (report : W → Index W C)
    {q₀ a₀ : ℝ} (ha : 0 < a₀) (hq : 0 < q₀) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hspare : ∀ i ∈ S, G.degree i < Fintype.card C)
    (hfloor : ∀ i ∈ S, 2 * (a₀ * q₀) ≤
      ((Reports.legal (G.neighborFinset i) (fun v => some (x v))).card : ℝ))
    (hcap : ∀ i ∈ S, ((G.neighborFinset i ∩ past i).card : ℝ) ≤ a₀ * q₀)
    (hpos : ∀ i ∈ S, ∀ v ∈ T ∪ l.toFinset, v ∉ past i → ∀ e, tests (report i) v ≠ .require e)
    (hnegT : ∀ i ∈ S, ∀ v ∈ T, v ∉ past i →
      tests (report i) v ≠ .forbid (Equiv.swap a b (x v)))
    (hnegB : ∀ i ∈ S, ∀ v ∈ l.toFinset, v ∉ past i → tests (report i) v ≠ .forbid (c v)) :
    Routing.likelihood G S past virtual report x ≤
      Routing.likelihood G S past virtual report (opposite a b T l c x) *
        Real.exp ((T ∪ l.toFinset).card / a₀) := by
  refine Routing.likelihood_le G S (T ∪ l.toFinset) past virtual report x _ ha hq hdeg
    hspare hfloor hcap opposite_changed_aux ?_
  intro i hi hp
  exact opposite_tests h i past virtual (report i) (hpos i hi) (hnegT i hi) (hnegB i hi) hp

/-- `route:ratio` with the size bound `|T| + |B_T| ≤ M`, e.g. `M = (1 + C₄) L`. -/
theorem route_ratio_le [Fintype C] {a b : C} {T : Finset W} {l : List W} {c x : W → C}
    (h : OppositeInput G L a b T l c x) (S : Finset W) (past : W → Finset W)
    (virtual : W → W → Option C) (report : W → Index W C)
    {q₀ a₀ M : ℝ} (ha : 0 < a₀) (hq : 0 < q₀) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hspare : ∀ i ∈ S, G.degree i < Fintype.card C)
    (hfloor : ∀ i ∈ S, 2 * (a₀ * q₀) ≤
      ((Reports.legal (G.neighborFinset i) (fun v => some (x v))).card : ℝ))
    (hcap : ∀ i ∈ S, ((G.neighborFinset i ∩ past i).card : ℝ) ≤ a₀ * q₀)
    (hpos : ∀ i ∈ S, ∀ v ∈ T ∪ l.toFinset, v ∉ past i → ∀ e, tests (report i) v ≠ .require e)
    (hnegT : ∀ i ∈ S, ∀ v ∈ T, v ∉ past i →
      tests (report i) v ≠ .forbid (Equiv.swap a b (x v)))
    (hnegB : ∀ i ∈ S, ∀ v ∈ l.toFinset, v ∉ past i → tests (report i) v ≠ .forbid (c v))
    (hM : (T.card : ℝ) + l.length ≤ M) :
    Routing.likelihood G S past virtual report x ≤
      Routing.likelihood G S past virtual report (opposite a b T l c x) * Real.exp (M / a₀) := by
  have h1 := route_ratio h S past virtual report ha hq hdeg hspare hfloor hcap hpos hnegT hnegB
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
  · apply div_le_div_of_nonneg_right _ ha.le
    have hc : (T ∪ l.toFinset).card ≤ T.card + l.length :=
      (card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le l) _)
    calc ((T ∪ l.toFinset).card : ℝ) ≤ T.card + l.length := by exact_mod_cast hc
      _ ≤ M := hM
  · unfold Routing.likelihood
    refine prod_nonneg fun i _ => div_nonneg ?_ (Nat.cast_nonneg _)
    unfold mass
    split
    · exact weight_nonneg _ _
    · exact le_rfl

omit [Fintype W] [DecidableEq W] in
/-- The preimages of a fixed opposite lift: a moved subset of a region of at
most `q l` sites, two old colours per moved site, and a specified draw of
probability at most `2 / (a q)` per moved site, cost at most `exp(4 l / a)`. -/
theorem opposite_preimages {a₀ : ℝ} {q l : ℕ} (ha : 0 < a₀) (hq : 0 < q) (N : Finset W)
    (hN : N.card ≤ q * l) :
    ∑ B ∈ N.powerset, (2 : ℝ) ^ B.card * (2 / (a₀ * q)) ^ B.card ≤ Real.exp (4 * l / a₀) := by
  have hpow : (1 + 2 * (2 / (a₀ * q))) ^ N.card =
      ∑ B ∈ N.powerset, (2 : ℝ) ^ B.card * (2 / (a₀ * q)) ^ B.card := by
    have := prod_one_add (f := fun _ : W => (2 : ℝ) * (2 / (a₀ * q))) N
    simp only [prod_const] at this
    rw [this]
    exact sum_congr rfl fun B _ => mul_pow _ _ _
  rw [← hpow]
  exact Routing.subset_growth ha hq hN

/-- The region of the moved sites has at most `q |T|` sites. -/
theorem nbhd_card {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q) (T : Finset W) :
    (nbhd G T).card ≤ q * T.card := by
  exact nbhd_card_le hdeg

end Endpoint.External.Route
