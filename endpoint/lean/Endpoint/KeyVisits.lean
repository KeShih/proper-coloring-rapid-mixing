import Endpoint.KeySum
import Endpoint.External.RouteIntegrateBad

/-! # `hv`, `hbad` and `herror` for a family of canonical routes

Let `F` be a `RouteFamily` (built by the concrete-law side, `Endpoint.RouteLocal`,
`Endpoint.ActualRouteLocal`) on the fine route partition whose active setups are
canonical: for every active edge-lift `(e, u)` there are a tag `t ∈ tags` (pair,
mark `j`, `J_exc`), a tree `T` and prohibitions `forbid` such that the source is good
(`SrcOK`), the regime holds (`Regime`), and `F.setup e u = setupOf (Γ.exT t) a j X T forbid`
with `X` the base of `u` (`Canonical`). The draw denominator is `A = ⌊a q⌋`.

* `recordSum_le`: the record sums of `RouteCongestionReduce` are at most
  `|tags| · 2 Mtag` (`visit_sum`, grouped by tag);
* `route_visits` (**`route:visits`**): the hypothesis `hv` of `ofRoutes` with
  `M = 2 J (N + 1) (6n + 2) |tags| 2 Mtag` (`visits_le_records`);
* `len_canonical`: the length bounds `hN` (with `N = 6 n`) and `len ≤ 6n + 1`;
* `hbad_canonical`, `herror_canonical`: with `good e u` the indicator of a good lift
  for the tag of `e`, every bad lift lies in `bad Γ K L` and the exceptional cost is
  `8 J (|tags| (C₂ 2^{-L} + errBound) + Σ_s ν(A_s < a_s q))`.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Routing Endpoint.External.Route
  Endpoint.External.RouteModel Endpoint.External.Discovery Endpoint.External.JointSupport
  Endpoint.External.RouteExplore Endpoint.External.RouteVisits

noncomputable section

namespace Endpoint.External.RouteIntegrate

universe u

variable {W H : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ} {t : TerminalLaw G q f p k₀}
  (Γ : Geom G q) {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
  {good : Fin E.count → Fin t.lifts → Bool}

/-- The active setups of `F` are canonical routes of good sources. -/
def Canonical (F : RouteFamily E h good Γ.D.F.routePartition) (K : Constants) (L : ℕ) : Prop :=
  F.A = ⌊K.af * q⌋₊ ∧
  ∀ e u, (E.lifts h good).source e u ≠ 0 → ∃ τg ∈ tags Γ K.k0, ∃ T : Finset W,
    ∃ forbid : W → Finset ℕ,
      Regime (Γ.exT τg) K L ∧ τg.2.1 ∈ (Γ.exT τg).core ∧
      SrcOK (Γ.exT τg) K τg.2.1 L ((t.joint.base u).val, T, forbid) ∧
      F.setup e u = setupOf (Γ.exT τg) K.af τg.2.1 (t.joint.base u).val T forbid

/-- The constant `Mtag` does not depend on the tag (it reads only the fine geometry). -/
theorem Mtag_tag (K : Constants) (L : ℕ) (τg : Tag W) :
    Mtag (Γ.exT τg) K L = Mtag (Γ.ex 0 1 ∅) K L := by
  rfl

variable {Γ}

/-- The length bounds of canonical routes. -/
theorem len_canonical {F : RouteFamily E h good Γ.D.F.routePartition} {K : Constants} {L : ℕ}
    (hF : Canonical Γ F K L) :
    (∀ e u, (E.lifts h good).source e u ≠ 0 →
      (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
        (F.setup e u).hset.card + (F.setup e u).m') ≤ 6 * Fintype.card W) ∧
    ∀ e u, (E.lifts h good).source e u ≠ 0 → (F.setup e u).len ≤ 6 * Fintype.card W + 1 := by
  have h1 : ∀ e u, (E.lifts h good).source e u ≠ 0 →
      (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
        (F.setup e u).hset.card + (F.setup e u).m') ≤ 6 * Fintype.card W := by
    intro e u hu
    obtain ⟨τg, -, T, forbid, -, -, -, hset⟩ := hF.2 e u hu
    rw [hset]
    exact Endpoint.External.RouteExplore.len_le _ _ _ _ _ _
  refine ⟨h1, fun e u hu => ?_⟩
  have h2 := h1 e u hu
  have h3 : (F.setup e u).len = (F.setup e u).bList.length + (F.setup e u).sList.length +
      (F.setup e u).m + 1 + (F.setup e u).hset.card + (F.setup e u).m' := rfl
  omega

private lemma riv_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

private lemma riv_factorProd_nonneg {Λ : Type*} {c : ℕ → Λ → ℝ} (hc : ∀ k x, 0 ≤ c k x)
    (ls : List Λ) : 0 ≤ Endpoint.External.RouteChain.factorProd c ls := by
  unfold Endpoint.External.RouteChain.factorProd
  apply List.prod_nonneg
  intro a ha
  rw [List.mem_mapIdx] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  exact hc _ _

/-- The record sums of canonical routes. -/
theorem recordSum_le {F : RouteFamily E h good Γ.D.F.routePartition} {K : Constants} {L : ℕ}
    (hF : Canonical Γ F K L) (τ : ℕ) (x : W → ℕ) :
    F.recordSum τ x ≤ (tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K L) := by
  classical
  let A := univ.filter fun eu : Fin E.count × Fin t.lifts => (E.lifts h good).source eu.1 eu.2 ≠ 0
  have hc : ∀ a : {eu // eu ∈ A}, ∃ τg ∈ tags Γ K.k0, ∃ T : Finset W,
      ∃ forbid : W → Finset ℕ,
      Regime (Γ.exT τg) K L ∧ τg.2.1 ∈ (Γ.exT τg).core ∧
      SrcOK (Γ.exT τg) K τg.2.1 L ((t.joint.base a.1.2).val, T, forbid) ∧
      F.setup a.1.1 a.1.2 = setupOf (Γ.exT τg) K.af τg.2.1 (t.joint.base a.1.2).val T forbid :=
    fun a => hF.2 a.1.1 a.1.2 (mem_filter.mp a.2).2
  choose τf hτf Tf ff hR hcore hok hsetup using hc
  have hMtag : 0 ≤ Mtag (Γ.ex 0 1 ∅) K L := by
    unfold Mtag Mkey C5
    positivity
  let T' : Finset (Tag W) := A.attach.image τf
  let src : Tag W → Finset (Source W) := fun τg =>
    (A.attach.filter fun a => τf a = τg).image fun a => ((t.joint.base a.1.2).val, Tf a, ff a)
  have h1 : F.firstRecords τ x ⊆
      T'.biUnion fun τg => firstLabels (Γ.exT τg) K τg.2.1 (src τg) τ x := by
    intro ls hls
    unfold RouteFamily.firstRecords at hls
    obtain ⟨eu, heu, hls⟩ := mem_biUnion.mp hls
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hls
    have heuA : eu ∈ A := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp heu).2⟩
    have hs : F.setup eu.1 eu.2 = setupOf (Γ.exT (τf ⟨eu, heuA⟩)) K.af (τf ⟨eu, heuA⟩).2.1
        (t.joint.base eu.2).val (Tf ⟨eu, heuA⟩) (ff ⟨eu, heuA⟩) := hsetup ⟨eu, heuA⟩
    apply mem_biUnion.mpr
    refine ⟨τf ⟨eu, heuA⟩, mem_image_of_mem _ (mem_attach _ _), ?_⟩
    unfold firstLabels
    apply mem_biUnion.mpr
    refine ⟨((t.joint.base eu.2).val, Tf ⟨eu, heuA⟩, ff ⟨eu, heuA⟩),
      mem_image.mpr ⟨⟨eu, heuA⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩, ?_⟩
    rw [hs] at hl ⊢
    exact mem_image_of_mem _ (mem_filter.mpr (mem_filter.mp hl))
  have h2 : F.secondRecords τ x ⊆
      T'.biUnion fun τg => secondLabels (Γ.exT τg) K τg.2.1 (src τg) τ x := by
    intro r hr
    unfold RouteFamily.secondRecords at hr
    obtain ⟨eu, heu, hr⟩ := mem_biUnion.mp hr
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hr
    have heuA : eu ∈ A := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp heu).2⟩
    have hs : F.setup eu.1 eu.2 = setupOf (Γ.exT (τf ⟨eu, heuA⟩)) K.af (τf ⟨eu, heuA⟩).2.1
        (t.joint.base eu.2).val (Tf ⟨eu, heuA⟩) (ff ⟨eu, heuA⟩) := hsetup ⟨eu, heuA⟩
    apply mem_biUnion.mpr
    refine ⟨τf ⟨eu, heuA⟩, mem_image_of_mem _ (mem_attach _ _), ?_⟩
    unfold secondLabels
    apply mem_biUnion.mpr
    refine ⟨((t.joint.base eu.2).val, Tf ⟨eu, heuA⟩, ff ⟨eu, heuA⟩),
      mem_image.mpr ⟨⟨eu, heuA⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩, ?_⟩
    rw [hs] at hl ⊢
    exact mem_image_of_mem _ (mem_filter.mpr (mem_filter.mp hl))
  by_cases hT : T'.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hT
    rw [hT, biUnion_empty, subset_empty] at h1 h2
    unfold RouteFamily.recordSum
    rw [h1, h2, sum_empty, sum_empty, add_zero]
    positivity
  obtain ⟨τ0, hτ0⟩ := hT
  obtain ⟨a0, -, -⟩ := mem_image.mp hτ0
  have hq : 4 ≤ q := by
    have := (hR a0).q10
    omega
  have hfac : ∀ ls : List (Label W), 0 ≤ RouteChain.factorProd (fun _ => factor G q F.A) ls :=
    riv_factorProd_nonneg (fun _ x => factor_nonneg F.A hq x)
  have hvs : ∀ τg ∈ T', (∑ ls ∈ firstLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
      RouteChain.factorProd (fun _ => factor G q F.A) ls) +
      ∑ r ∈ secondLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
        RouteChain.factorProd (fun _ => factor G q F.A) r.1 ≤ 2 * Mtag (Γ.ex 0 1 ∅) K L := by
    intro τg hτg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hτg
    have hsrc : ∀ s ∈ src (τf a), SrcOK (Γ.exT (τf a)) K (τf a).2.1 L s := by
      intro s hs
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
      have hb' := (mem_filter.mp hb).2
      have := hok b
      rw [hb'] at this
      exact this
    have := visit_sum (hR a) (hcore a) hsrc τ x
    rw [Mtag_tag] at this
    rw [hF.1]
    exact this
  have hT'sub : T' ⊆ tags Γ K.k0 := by
    intro τg hτg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hτg
    exact hτf a
  unfold RouteFamily.recordSum
  calc (∑ ls ∈ F.firstRecords τ x, RouteChain.factorProd (fun _ => factor G q F.A) ls) +
        ∑ r ∈ F.secondRecords τ x, RouteChain.factorProd (fun _ => factor G q F.A) r.1
      ≤ (∑ ls ∈ T'.biUnion fun τg => firstLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) ls) +
        ∑ r ∈ T'.biUnion fun τg => secondLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) r.1 :=
        add_le_add (sum_le_sum_of_subset_of_nonneg h1 fun i _ _ => hfac i)
          (sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => hfac i.1)
    _ ≤ (∑ τg ∈ T', ∑ ls ∈ firstLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) ls) +
        ∑ τg ∈ T', ∑ r ∈ secondLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) r.1 :=
        add_le_add (riv_sum_biUnion_le _ _ _ hfac) (riv_sum_biUnion_le _ _ _ fun r => hfac r.1)
    _ = ∑ τg ∈ T', ((∑ ls ∈ firstLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) ls) +
        ∑ r ∈ secondLabels (Γ.exT τg) K τg.2.1 (src τg) τ x,
          RouteChain.factorProd (fun _ => factor G q F.A) r.1) := sum_add_distrib.symm
    _ ≤ ∑ _τg ∈ T', 2 * Mtag (Γ.ex 0 1 ∅) K L := sum_le_sum hvs
    _ = T'.card * (2 * Mtag (Γ.ex 0 1 ∅) K L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K L) := by
        gcongr

/-- **`route:visits`**: the congestion hypothesis `hv` of `ofRoutes`. -/
theorem route_visits {F : RouteFamily E h good Γ.D.F.routePartition} {K : Constants} {L : ℕ}
    (hF : Canonical Γ F K L) (hc : Γ.D.F.routePartition.Covers) {N : ℕ}
    (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
      (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
        (F.setup e u).hset.card + (F.setup e u).m') ≤ N)
    (hq : 4 ≤ q) (hJ : 0 ≤ J)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (x : ↥(Ω G (unifList q))) :
    ((E.lifts h good).routed (F.paths hc hN) F.edge).visits x ≤
      (2 * J * ((N : ℝ) + 1) * (6 * Fintype.card W + 2) *
        ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K L))) *
        (1 / (Ω G (unifList q)).card) := by
  have hL := (len_canonical hF).2
  have hv := F.visits_le_records hc hN hq hJ hμ (L := 6 * Fintype.card W + 1) hL x
  refine hv.trans ?_
  have hsum : ∑ τ ∈ range (6 * Fintype.card W + 1 + 1), F.recordSum τ x.val ≤
      (6 * Fintype.card W + 2) * ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K L)) := by
    refine (sum_le_sum fun τ _ => recordSum_le hF τ x.val).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_rfl
  have h0 : 0 ≤ 2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) * ((N : ℝ) + 1) := by positivity
  calc 2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) * ((N : ℝ) + 1) *
        ∑ τ ∈ range (6 * Fintype.card W + 1 + 1), F.recordSum τ x.val
      ≤ 2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) * ((N : ℝ) + 1) *
        ((6 * Fintype.card W + 2) * ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K L))) :=
        mul_le_mul_of_nonneg_left hsum h0
    _ = _ := by ring

open scoped Classical in
/-- The good lifts: `good e u` is the indicator of `Good` for the tag of `e`. -/
def goodOf (K : Constants) (L : ℕ) (tagOf : Fin E.count → Tag W) (e : Fin E.count)
    (u : Fin t.lifts) : Bool :=
  decide (Good (Γ.exT (tagOf e)) K (tagOf e).2.1 L (t.joint.base u).val)

/-- `hbad` of `ofRoutes`: every bad lift at an endpoint of an edge lies in `bad`,
provided the lifts at the endpoints of an edge are marked colourings of its tag. -/
theorem hbad_canonical {K : Constants} {L : ℕ} {tagOf : Fin E.count → Tag W}
    (hmark : ∀ e b u, t.outcome u = E.finish e b → tagOf e ∈ tags Γ K.k0 ∧
      (tagOf e).2.1 ∈ (Γ.exT (tagOf e)).core ∧
      (Γ.exT (tagOf e)).IsUser (t.joint.base u).val (tagOf e).2.1) :
    ∀ e b u, t.outcome u = E.finish e b → goodOf (Γ := Γ) K L tagOf e u = false →
      t.joint.base u ∈ bad Γ K L := by
  intro e b u hu hg
  obtain ⟨ht, hj, hm⟩ := hmark e b u hu
  have hng : ¬ Good (Γ.exT (tagOf e)) K (tagOf e).2.1 L (t.joint.base u).val := by
    simpa [goodOf] using hg
  rcases good_or_fail Γ ht (t.joint.base u).property hj hm with hgd | hfail
  · exact absurd hgd hng
  · unfold bad
    exact mem_filter.mpr ⟨mem_univ _, hfail⟩

/-- `herror` of `ofRoutes` in explicit form. -/
theorem herror_canonical (hS : Scale Γ.D) (hf : finNormSq (Ω G (unifList q)) f = 1)
    {K : Constants} (hK : ∀ τg ∈ tags Γ K.k0, Choice (Γ.exT τg) K) (hKD : Γ.Matches K)
    (h2a : 2 * K.af ≤ Γ.D.aMin) (L : ℕ) (hJ : 0 ≤ J) :
    8 * (J * ∑ x ∈ bad Γ K L, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      8 * J * ((tags Γ K.k0).card * (K.C2 Γ.D.F.η / 2 ^ L + errBound Γ.D f) +
        ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s) := by
  have hb := bad_mass Γ hS hf hK hKD h2a L
  rw [mul_assoc 8 J]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hJ) (by norm_num)

end Endpoint.External.RouteIntegrate
