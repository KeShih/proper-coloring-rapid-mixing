import Endpoint.External.RouteDraw
import Endpoint.External.RouteJoint

/-! # The actual routes in the terminal comparison

`RouteFamily` attaches to every edge `e` and source lift `u` of positive
source mass the route distribution of Section 11 (`Setup`), and to every
opposite lift `X†` its lift with the same history (`dstLift`). The paths are
indexed by `(e, u, run)`; the weight of a path is the probability of its run.
`ofRoutes` is `ofMeetings` for these paths with

* `hn` discharged: the route distribution is normalised (`sum_prob_route`);
* `hs`, `hsrc`, `hdst`, `hd` from the construction and the lift data;
* `hdraw` discharged: runs reaching the same `X†` share their boundary draws
  (`draw_le`);
* `hlike` discharged from the history factorisation (`HistoryFactor`,
  `hlike_of_factors`), with `K = exp(M/a₀)`.

The congestion bound `hv`, the exceptional-set inputs, the structural
identification `hident` and the numeric budgets remain hypotheses.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Routing Endpoint.Pinning
  Endpoint.External.Route Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W H : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ} {t : TerminalLaw G q f p k₀}

/-- The actual route distributions attached to the edges and source lifts. -/
structure RouteFamily (E : TerminalEdges t) {J : ℝ} (h : E.IncidenceBound J)
    (good : Fin E.count → Fin t.lifts → Bool) (P : BlockPartition G q) where
  setup : Fin E.count → Fin t.lifts → Setup P
  dstLift : Fin E.count → Fin t.lifts → (W → ℕ) → Fin t.lifts
  b₀ : Fin P.blocks
  A : ℕ
  A_pos : 0 < A
  valid : ∀ e u, (E.lifts h good).source e u ≠ 0 → (setup e u).Valid
  numeric : ∀ e u, (E.lifts h good).source e u ≠ 0 → (setup e u).Numeric A
  donors : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    ∀ l ∈ (setup e u).chain.runs 0 (setup e u).tD (setup e u).init,
      (setup e u).DonorInputs ((setup e u).at' l (setup e u).tD).1
  base_src : ∀ e u, (E.lifts h good).source e u ≠ 0 → (setup e u).X = (t.joint.base u).val
  base_dst : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    ∀ l ∈ (setup e u).chain.runs 0 (setup e u).len (setup e u).init,
      (t.joint.base (dstLift e u ((setup e u).toMeeting l b₀).dagger)).val =
        ((setup e u).toMeeting l b₀).dagger
  outcome_dst : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    ∀ l ∈ (setup e u).chain.runs 0 (setup e u).len (setup e u).init,
      t.outcome (dstLift e u ((setup e u).toMeeting l b₀).dagger) =
        E.finish e (!(E.lifts h good).side e)

namespace RouteFamily

variable {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
  {good : Fin E.count → Fin t.lifts → Bool} {P : BlockPartition G q} (F : RouteFamily E h good P)

open scoped Classical in
/-- The paths: active edge, source lift and run. -/
noncomputable def idx : Finset (Fin E.count × Fin t.lifts × List (State W)) :=
  (univ.filter fun eu : Fin E.count × Fin t.lifts => (E.lifts h good).source eu.1 eu.2 ≠ 0).biUnion
    fun eu => ((F.setup eu.1 eu.2).chain.runs 0 (F.setup eu.1 eu.2).len
      (F.setup eu.1 eu.2).init).image fun l => (eu.1, eu.2, l)

noncomputable def count : ℕ := F.idx.card

noncomputable def entry (i : Fin F.count) : Fin E.count × Fin t.lifts × List (State W) :=
  (F.idx.equivFin.symm i).val

noncomputable def edge (i : Fin F.count) : Fin E.count := (F.entry i).1
noncomputable def src (i : Fin F.count) : Fin t.lifts := (F.entry i).2.1
noncomputable def run (i : Fin F.count) : List (State W) := (F.entry i).2.2

noncomputable def meet (i : Fin F.count) : MeetingData P :=
  (F.setup (F.edge i) (F.src i)).toMeeting (F.run i) F.b₀

noncomputable def wt (i : Fin F.count) : ℝ :=
  (F.setup (F.edge i) (F.src i)).chain.prob 0 (F.setup (F.edge i) (F.src i)).init (F.run i)

noncomputable def dst (i : Fin F.count) : Fin t.lifts :=
  F.dstLift (F.edge i) (F.src i) (F.meet i).dagger

theorem active (i : Fin F.count) :
    (E.lifts h good).source (F.edge i) (F.src i) ≠ 0 ∧
      F.run i ∈ (F.setup (F.edge i) (F.src i)).chain.runs 0 (F.setup (F.edge i) (F.src i)).len
        (F.setup (F.edge i) (F.src i)).init := by
  classical
  have hm : F.entry i ∈ F.idx := (F.idx.equivFin.symm i).2
  unfold idx at hm
  rw [mem_biUnion] at hm
  obtain ⟨eu, heu, hm⟩ := hm
  rw [mem_image] at hm
  obtain ⟨l, hl, he⟩ := hm
  rw [mem_filter] at heu
  have h1 : F.edge i = eu.1 := by simp only [edge, ← he]
  have h2 : F.src i = eu.2 := by simp only [src, ← he]
  have h3 : F.run i = l := by simp only [run, ← he]
  rw [h1, h2, h3]
  exact ⟨heu.2, hl⟩

theorem wt_nonneg (i : Fin F.count) : 0 ≤ F.wt i := by
  exact UChain.prob_nonneg _ _ _ _

theorem meet_hyp (hc : P.Covers) (i : Fin F.count) : MeetingHyp (F.meet i) (blockOwner P hc) := by
  exact (F.setup (F.edge i) (F.src i)).toMeeting_hyp (F.valid _ _ (F.active i).1) hc F.b₀
    (F.active i).2

theorem base_src' (i : Fin F.count) : (t.joint.base (F.src i)).val = (F.meet i).x := by
  exact (F.base_src _ _ (F.active i).1).symm

theorem base_dst' (i : Fin F.count) : (t.joint.base (F.dst i)).val = (F.meet i).dagger := by
  exact F.base_dst _ _ (F.active i).1 _ (F.active i).2

theorem len_le {N : ℕ} (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ N) (i : Fin F.count) :
    (F.meet i).routeLen ≤ N := by
  have hA := F.active i
  have h1 := (F.setup (F.edge i) (F.src i)).h1_length (F.valid _ _ hA.1) hA.2
  have h2 := hN _ _ hA.1
  simp only [meet, MeetingData.routeLen, MeetingData.commonLen, Setup.toMeeting]
  omega

/-- The actual path family. -/
noncomputable def paths (hc : P.Covers) {N : ℕ} (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ N) :
    Paths ↥(Ω G (unifList q)) (Fin t.lifts) (Fin P.blocks) (Fin F.count) N t.joint
      (blockMean P f) :=
  pathsOfMeetings P t.joint f N F.wt F.wt_nonneg F.src F.dst F.meet (blockOwner P hc) F.b₀
    (F.meet_hyp hc) (F.len_le hN) F.base_src' F.base_dst'

private lemma sum_entry (φ : Fin E.count × Fin t.lifts × List (State W) → ℝ) :
    ∑ i : Fin F.count, φ (F.entry i) = ∑ x ∈ F.idx, φ x := by
  rw [← Finset.sum_coe_sort F.idx φ]
  exact Equiv.sum_comp F.idx.equivFin.symm (fun x => φ x.val)

private lemma entry_inj {i i' : Fin F.count} (h : F.entry i = F.entry i') : i = i' :=
  F.idx.equivFin.symm.injective (Subtype.ext h)

private lemma mem_idx {x : Fin E.count × Fin t.lifts × List (State W)} :
    x ∈ F.idx ↔ (E.lifts h good).source x.1 x.2.1 ≠ 0 ∧
      x.2.2 ∈ (F.setup x.1 x.2.1).chain.runs 0 (F.setup x.1 x.2.1).len (F.setup x.1 x.2.1).init := by
  classical
  unfold idx
  constructor
  · intro hx
    obtain ⟨eu, heu, hx⟩ := mem_biUnion.1 hx
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    exact ⟨(mem_filter.1 heu).2, hl⟩
  · rintro ⟨h1, h2⟩
    exact mem_biUnion.2 ⟨(x.1, x.2.1), mem_filter.2 ⟨mem_univ _, h1⟩, mem_image.2 ⟨x.2.2, h2, rfl⟩⟩

/-- `hn`: the route distribution of every active source is normalised. -/
theorem normalized (hc : P.Covers) {N : ℕ} (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ N) :
    (E.lifts h good).Normalized (F.paths hc hN) F.edge := by
  intro e u hu
  show ∑ i : Fin F.count, (if (F.edge i, F.src i) = (e, u) then F.wt i else 0) = 1
  classical
  let φ : Fin E.count × Fin t.lifts × List (State W) → ℝ := fun x =>
    if (x.1, x.2.1) = (e, u) then
      (F.setup x.1 x.2.1).chain.prob 0 (F.setup x.1 x.2.1).init x.2.2 else 0
  have h1 : ∑ i : Fin F.count, (if (F.edge i, F.src i) = (e, u) then F.wt i else 0) =
      ∑ i : Fin F.count, φ (F.entry i) := rfl
  rw [h1, F.sum_entry φ]
  have hsub : ((F.setup e u).chain.runs 0 (F.setup e u).len (F.setup e u).init).image
      (fun l => (e, u, l)) ⊆ F.idx := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    exact F.mem_idx.2 ⟨hu, hl⟩
  rw [← Finset.sum_subset hsub ?_]
  · rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
    simp only [φ, if_pos rfl]
    exact (F.setup e u).sum_prob_route (F.valid e u hu) F.A_pos (F.numeric e u hu) (F.donors e u hu)
  · intro x hx hnot
    simp only [φ]
    rw [if_neg]
    intro hxe
    apply hnot
    obtain ⟨x1, x2, x3⟩ := x
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact mem_image.2 ⟨x3, (F.mem_idx.1 hx).2, rfl⟩

theorem outcome (i : Fin F.count) :
    t.outcome (F.dst i) = E.finish (F.edge i) (!(E.lifts h good).side (F.edge i)) := by
  exact F.outcome_dst _ _ (F.active i).1 _ (F.active i).2

/-- `hdraw` for the actual paths. -/
theorem draw (hq : 0 < q) (i : Fin F.count) :
    ∑ i' ∈ univ.filter (fun i' => F.dst i' = F.dst i ∧ F.edge i' = F.edge i ∧ F.src i' = F.src i),
        F.wt i' ≤ (2 / (((F.A : ℝ) / q) * q)) ^ ((F.meet i).clearList.toFinset).card := by
  classical
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [div_mul_cancel₀ _ hq']
  have hA := F.active i
  have key := (F.setup (F.edge i) (F.src i)).draw_le (F.valid _ _ hA.1) F.A_pos
    (F.numeric _ _ hA.1) F.b₀ (F.meet i).dagger
  refine le_trans ?_ key
  calc ∑ i' ∈ univ.filter (fun i' => F.dst i' = F.dst i ∧ F.edge i' = F.edge i ∧ F.src i' = F.src i),
        F.wt i'
      = ∑ i' ∈ univ.filter (fun i' => F.dst i' = F.dst i ∧ F.edge i' = F.edge i ∧
          F.src i' = F.src i),
          (F.setup (F.edge i) (F.src i)).chain.prob 0 (F.setup (F.edge i) (F.src i)).init
            (F.run i') := by
        refine sum_congr rfl fun i' hi' => ?_
        obtain ⟨_, h2, h3⟩ := (mem_filter.1 hi').2
        simp only [wt, h2, h3]
    _ = ∑ l ∈ (univ.filter (fun i' => F.dst i' = F.dst i ∧ F.edge i' = F.edge i ∧
          F.src i' = F.src i)).image F.run,
          (F.setup (F.edge i) (F.src i)).chain.prob 0 (F.setup (F.edge i) (F.src i)).init l := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        obtain ⟨_, ha2, ha3⟩ := (mem_filter.1 ha).2
        obtain ⟨_, hb2, hb3⟩ := (mem_filter.1 hb).2
        apply F.entry_inj
        exact Prod.ext (ha2.trans hb2.symm) (Prod.ext (ha3.trans hb3.symm) hab)
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨i', hi', rfl⟩ := mem_image.1 hl
          obtain ⟨hd, h2, h3⟩ := (mem_filter.1 hi').2
          have hA' := F.active i'
          rw [h2, h3] at hA'
          refine mem_filter.2 ⟨hA'.2, ?_⟩
          have e1 := F.base_dst' i'
          have e2 := F.base_dst' i
          rw [hd] at e1
          rw [← e2, e1]
          simp only [meet, h2, h3]
        · intro l _ _
          exact UChain.prob_nonneg _ _ _ _

end RouteFamily

open scoped Classical in
/-- The terminal data from the actual routes. -/
noncomputable def ofRoutes [NeZero q] {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
    {good : Fin E.count → Fin t.lifts → Bool} {P : BlockPartition G q}
    (F : RouteFamily E h good P) (hc : P.Covers) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hT : TreeBound G (unifList q)) {N d A' m : ℕ}
    (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
      (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
        (F.setup e u).hset.card + (F.setup e u).m') ≤ N)
    (mark : Fin F.count → Fin m) (treeOf : Fin t.lifts → Fin q × Fin q × Fin m → Finset W) {l : ℕ}
    (hpair : ∀ i, (F.meet i).a < q ∧ (F.meet i).b < q)
    (htree : ∀ i, (F.meet i).T = treeOf (F.dst i) (meetingTag F.meet hpair mark i))
    (hTl : ∀ i, (F.meet i).T.card ≤ l)
    (hident : ∀ i i', F.dst i' = F.dst i → mark i' = mark i → (F.meet i').a = (F.meet i).a →
      (F.meet i').b = (F.meet i).b → (F.meet i').x = (F.meet i).x →
        F.edge i' = F.edge i ∧ F.src i' = F.src i)
    {a₀ q₀ Mt : ℝ} (ha₀ : 0 < a₀) (hq₀ : 0 < q₀) (hdeg₀ : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hist : ∀ i, HistoryFactor G q t.joint.joint (F.src i) (F.dst i) (F.meet i).a (F.meet i).b
      (F.meet i).T (F.meet i).clearList (F.meet i).clearColor (F.meet i).x a₀ q₀)
    (hMt : ∀ i, ((F.meet i).T.card : ℝ) + (F.meet i).clearList.length ≤ Mt)
    (bad : Finset ↥(Ω G (unifList q))) {M Fb : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hq : 0 < q)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false → t.joint.base u ∈ bad)
    (hv : ∀ x, ((E.lifts h good).routed (F.paths hc hN) F.edge).visits x ≤
      M * (1 / (Ω G (unifList q)).card))
    (hfirst : 2 * J ≤ Fb)
    (hlast : Fintype.card (Fin q × Fin q × Fin m) * (2 * (J * Real.exp (Mt / a₀))) *
      Real.exp (4 * l / ((F.A : ℝ) / q)) ≤ Fb)
    (henergy : 12 * (N : ℝ) * M * (blockC.{u} * (q : ℝ) ^ 80) ≤ ((Fintype.card W : ℝ) + 1) ^ A')
    (hloss : 6 * Fb + 8 * J ≤ ((Fintype.card W : ℝ) + 1) ^ A')
    (herror : 8 * (J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ d) :
    TerminalData G q f p k₀ d A' :=
  ofMeetings E h good P hdeg hT F.wt F.wt_nonneg F.src F.dst F.edge F.meet (blockOwner P hc) F.b₀
    (F.meet_hyp hc) (F.len_le hN) F.base_src' F.base_dst' hpair mark treeOf htree hTl hident bad
    hM hJ (Real.exp_pos _).le (div_pos (by exact_mod_cast F.A_pos) (by exact_mod_cast hq)) hq
    (F.normalized hc hN) (fun i => (F.active i).1) F.outcome hμ hbad
    (fun i => hlike_of_factors (F.meet_hyp hc) hist ha₀ hq₀ hdeg₀ hMt i)
    (F.draw hq) hv hfirst hlast henergy hloss herror

end Endpoint.External.RouteModel
