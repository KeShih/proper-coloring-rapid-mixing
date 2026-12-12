import ColoringFiveQuarters.Defs

/-! # A report on a uniform list-colouring problem

An erased vertex becomes isolated with a prescribed dummy label. A positive
test leaves a singleton list on its pinned vertex, which retains its edges.
Tests on slots with known values may be evaluated before this step. The
remaining tests are unary constraints on the other coordinates.

This representation keeps every colouring on the same type of vertices,
even after steps at adjacent centres.
-/

namespace Endpoint.Erasure

open Finset ColoringFiveQuarters

noncomputable section

variable {V C : Type*}

def isolate (G : SimpleGraph V) (i : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ i ∧ v ≠ i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    DecidableRel (isolate G i).Adj :=
  inferInstanceAs (DecidableRel fun u v => G.Adj u v ∧ u ≠ i ∧ v ≠ i)

lemma isolate_adj (G : SimpleGraph V) (i u v : V) :
    (isolate G i).Adj u v ↔ G.Adj u v ∧ u ≠ i ∧ v ≠ i := Iff.rfl

variable [DecidableEq V]

def lists (L : V → Finset C) (i : V) (d : C) (a : V → C → Bool) (v : V) : Finset C :=
  if v = i then {d} else (L v).filter fun c => a v c

def project (i : V) (d : C) (x : V → C) : V → C := recolor x i d

def eligible (i : V) (a : V → C → Bool) (x : V → C) : Prop :=
  ∀ v, v ≠ i → a v (x v) = true

instance [Fintype V] (i : V) (a : V → C → Bool) (x : V → C) :
    Decidable (eligible i a x) := by unfold eligible; infer_instance

variable [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (i : V) (d : C) (a : V → C → Bool)

def child : Finset (V → C) := Ω (isolate G i) (lists L i d a)

def accepted : Finset (V → C) := (Ω G L).filter (eligible i a)

lemma project_mem {x : V → C} (hx : x ∈ accepted G L i a) :
    project i d x ∈ child G L i d a := by
  obtain ⟨h, ha⟩ := mem_filter.mp hx
  obtain ⟨hL, hG⟩ := (mem_Ω_iff G L x).mp h
  refine (mem_Ω_iff _ _ _).mpr ⟨fun v => ?_, fun v w hvw => ?_⟩
  · by_cases hv : v = i
    · simp [lists, project, recolor, hv]
    · simpa [lists, project, recolor, hv] using And.intro (hL v) (ha v hv)
  · obtain ⟨hv, hv', hw'⟩ := (isolate_adj G i v w).mp hvw
    simpa [project, recolor, hv', hw'] using hG v w hv

lemma lift_mem {y : V → C} (hy : y ∈ child G L i d a) {c : C} (hc : c ∈ avail G L y i) :
    recolor y i c ∈ accepted G L i a := by
  obtain ⟨hl, hg⟩ := (mem_Ω_iff _ _ _).mp hy
  obtain ⟨hcL, hca⟩ := mem_filter.mp hc
  have hj : ∀ v, v ≠ i → y v ∈ L v ∧ a v (y v) = true := by
    intro v hv
    simpa [lists, hv] using hl v
  refine mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro v
    by_cases hv : v = i
    · simpa [recolor, hv] using hcL
    · simpa [recolor, hv] using (hj v hv).1
  · intro v w hvw
    by_cases hv : v = i
    · subst v
      simpa [recolor, hvw.ne.symm] using (hca w hvw).symm
    by_cases hw : w = i
    · subst w
      simpa [recolor, hv] using hca v hvw.symm
    · simpa [recolor, hv, hw] using hg v w ⟨hvw, hv, hw⟩
  · intro v hv
    simpa [recolor, hv] using (hj v hv).2

lemma project_lift {y : V → C} (hy : y ∈ child G L i d a) (c : C) :
    project i d (recolor y i c) = y := by
  have hd : y i = d := by simpa [lists] using ((mem_Ω_iff _ _ _).mp hy).1 i
  ext v
  by_cases hv : v = i
  · simpa [project, recolor, hv] using hd.symm
  · simp [project, recolor, hv]

/-- Exactly the available colours give lifts of a child assignment. -/
lemma fiber {y : V → C} (hy : y ∈ child G L i d a) :
    (accepted G L i a).filter (fun x => project i d x = y) =
      (avail G L y i).image (recolor y i) := by
  ext x
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨x i, ?_, ?_⟩
    · unfold project
      rw [avail_recolor_same]
      exact self_mem_avail (mem_filter.mp hx).1 i
    · simp [project, recolor]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨lift_mem G L i d a hy hc, project_lift G L i d a hy c⟩

/-- The report's probability on one assignment. -/
def probability (w : ℝ) (x : V → C) : ℝ :=
  if eligible i a x then w / (availCard G L x i : ℝ) else 0

/-- The mass identity (7) suffices for stochastic normalization. -/
lemma probability_sum {Y : Type*} [Fintype Y] (tests : Y → V → C → Bool) (w : Y → ℝ)
    {x : V → C} (hx : x ∈ Ω G L)
    (h : (∑ y, if eligible i (tests y) x then w y else 0) = (availCard G L x i : ℝ)) :
    ∑ y, probability G L i (tests y) (w y) x = 1 := by
  have hpos : (availCard G L x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hx i).ne'
  rw [← div_self hpos, ← h, sum_div]
  simp only [h, probability, ite_div, zero_div]

/-- For any parent observable, conditional averaging over lifts is the
original heat-bath operator at the erased centre. This identity also
covers empty child spaces. -/
theorem lift_sum (w : ℝ) (f : (V → C) → ℝ) :
    ∑ x ∈ Ω G L, probability G L i a w x * f x =
      w * ∑ y ∈ child G L i d a, Pv G L i f y := by
  have hm : ∀ x ∈ accepted G L i a, project i d x ∈ child G L i d a :=
    fun _ hx => project_mem G L i d a hx
  have hacc : ∑ x ∈ Ω G L, probability G L i a w x * f x =
      ∑ x ∈ accepted G L i a, w / (availCard G L x i : ℝ) * f x := by
    simp only [probability, accepted, sum_filter, ite_mul, zero_mul]
  rw [hacc, ← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have hinj : Set.InjOn (recolor y i) (avail G L y i) := by
    intro b _ c _ hbc
    simpa [recolor] using congrFun hbc i
  rw [fiber G L i d a hy, sum_image hinj]
  simp only [Pv, availCard, avail_recolor_same, ← mul_sum]
  ring

/-- The denominator of the report probability cancels the size of each
fibre. Each child point therefore receives exactly the same mass. -/
theorem disintegrate (hsp : G.degree i < (L i).card) (w : ℝ) (f : (V → C) → ℝ) :
    ∑ x ∈ Ω G L, probability G L i a w x * f (project i d x) =
      w * ∑ y ∈ child G L i d a, f y := by
  rw [lift_sum G L i d a w (fun x => f (project i d x))]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have hp : 0 < availCard G L y i :=
    (Nat.sub_pos_of_lt hsp).trans_le (availCard_ge_sub_degree G L y i)
  have hn : (availCard G L y i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold Pv
  simp only [project_lift G L i d a hy, sum_const, nsmul_eq_mul]
  change (availCard G L y i : ℝ) * f y / (availCard G L y i : ℝ) = f y
  exact mul_div_cancel_left₀ _ hn

/-- The one-step history probability in (8). -/
theorem report_mass (hsp : G.degree i < (L i).card) (w : ℝ) :
    finE (Ω G L) (probability G L i a w) =
      w * (child G L i d a).card / (Ω G L).card := by
  unfold finE
  congr 1
  simpa using disintegrate G L i d a hsp w (fun _ => 1)

/-- The conditional residual problem is uniform. -/
theorem conditional_uniform (hsp : G.degree i < (L i).card) (w : ℝ) (f : (V → C) → ℝ) :
    finE (Ω G L) (fun x => probability G L i a w x * f (project i d x)) =
      finE (Ω G L) (probability G L i a w) * finE (child G L i d a) f := by
  rw [report_mass G L i d a hsp]
  unfold finE
  rw [disintegrate G L i d a hsp]
  by_cases h : (child G L i d a).card = 0
  · rw [card_eq_zero.mp h]
    simp
  · have hn : ((child G L i d a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hn]

section Spare

omit [DecidableEq C] in
lemma degree_after {v : V} (hv : v ≠ i) :
    (isolate G i).degree v + (if G.Adj v i then 1 else 0) = G.degree v := by
  have he : (isolate G i).neighborFinset v = (G.neighborFinset v).erase i := by
    ext u
    simp [isolate_adj, hv, and_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree G, he]
  by_cases h : G.Adj v i
  · rw [if_pos h, card_erase_add_one (G.mem_neighborFinset v i |>.mpr h)]
  · rw [if_neg h, erase_eq_of_notMem (by simpa using h), add_zero]

omit [DecidableEq C] [Fintype V] in
lemma lists_eq {v : V} (hv : v ≠ i) (h : ∀ c ∈ L v, a v c = true) :
    lists L i d a v = L v := by
  rw [lists, if_neg hv, filter_eq_self.mpr h]

omit [DecidableEq C] in
/-- A surviving neighbour with no negative restriction gains a spare. -/
theorem spare_gain {v : V} (hvi : G.Adj v i) (h : ∀ c ∈ L v, a v c = true)
    {s : ℕ} (hs : G.degree v + s ≤ (L v).card) :
    (isolate G i).degree v + (s + 1) ≤ (lists L i d a v).card := by
  rw [lists_eq L i d a hvi.ne h]
  have hd := degree_after G i hvi.ne
  rw [if_pos hvi] at hd
  omega

/-- No surviving site loses spare. A tested neighbour may lose a single
colour, and other surviving lists remain unchanged. -/
theorem spare_preserved {v : V} (hv : v ≠ i)
    (h : (∀ c ∈ L v, a v c = true) ∨
      (G.Adj v i ∧ ∃ b, ∀ c ∈ L v, c ≠ b → a v c = true))
    {s : ℕ} (hs : G.degree v + s ≤ (L v).card) :
    (isolate G i).degree v + s ≤ (lists L i d a v).card := by
  have hd := degree_after G i hv
  rcases h with ha | ⟨hvi, b, hb⟩
  · rw [lists_eq L i d a hv ha]
    omega
  · rw [if_pos hvi] at hd
    have hsub : (L v).erase b ⊆ lists L i d a v := by
      intro c hc
      obtain ⟨hcb, hcl⟩ := mem_erase.mp hc
      rw [lists, if_neg hv]
      exact mem_filter.mpr ⟨hcl, hb c hcl hcb⟩
    exact le_trans (by rw [card_erase_eq_ite]; split <;> omega) (card_le_card hsub)

end Spare

/-! A fixed sequence of reports along one branch. The tests at each step
have already been evaluated on the known virtual slots. -/

structure State (V C : Type*) where
  graph : SimpleGraph V
  adj : DecidableRel graph.Adj
  palette : V → Finset C

inductive Step (V C : Type*) where
  | skip
  | erase (v : V) (test : V → C → Bool) (w : ℝ)

namespace Step

def weight : Step V C → ℝ
  | skip => 1
  | erase _ _ w => w

def label (d : C) : Step V C → (V → C) → (V → C)
  | skip => id
  | erase i _ _ => project i d

end Step

namespace State

variable (s : State V C)

def space : Finset (V → C) :=
  letI := s.adj
  Ω s.graph s.palette

def next (d : C) : Step V C → State V C
  | .skip => s
  | .erase j b _ =>
    letI := s.adj
    ⟨isolate s.graph j, inferInstance, lists s.palette j d b⟩

def allowed : Step V C → Prop
  | .skip => True
  | .erase j _ _ =>
    letI := s.adj
    s.graph.degree j < (s.palette j).card

def chance : Step V C → (V → C) → ℝ
  | .skip => fun _ => 1
  | .erase j b w =>
    letI := s.adj
    probability s.graph s.palette j b w

def finish (s : State V C) (d : C) : List (Step V C) → State V C
  | [] => s
  | z :: zs => (s.next d z).finish d zs

def valid (s : State V C) (d : C) : List (Step V C) → Prop
  | [] => True
  | z :: zs => s.allowed z ∧ (s.next d z).valid d zs

/-- Probability of the whole branch times an observable of its final labels. -/
def run (s : State V C) (d : C) (f : (V → C) → ℝ) : List (Step V C) → (V → C) → ℝ
  | [] => f
  | z :: zs => fun x => s.chance z x * (s.next d z).run d f zs (z.label d x)

lemma one_step (z : Step V C) (h : s.allowed z) (f : (V → C) → ℝ) :
    ∑ x ∈ s.space, s.chance z x * f (z.label d x) =
      z.weight * ∑ y ∈ (s.next d z).space, f y := by
  cases z with
  | skip => simp [chance, next, Step.label, Step.weight]
  | erase j b w =>
    let _ := s.adj
    exact disintegrate s.graph s.palette j d b h w f

/-- Exact disintegration for a branch, proved without cancellation of
intermediate space sizes. Empty intermediate residual spaces are allowed. -/
theorem branch (zs : List (Step V C)) (h : s.valid d zs) (f : (V → C) → ℝ) :
    ∑ x ∈ s.space, s.run d f zs x =
      (zs.map Step.weight).prod * ∑ y ∈ (s.finish d zs).space, f y := by
  induction zs generalizing s with
  | nil => simp [run, finish]
  | cons z zs ih =>
    rw [valid] at h
    simp only [run, finish, List.map_cons, List.prod_cons, mul_assoc]
    rw [s.one_step d z h.1, ih _ h.2]

/-- Equation (8) for a fixed scheduled tuple, including skipped steps. -/
theorem history_mass (zs : List (Step V C)) (h : s.valid d zs) :
    finE s.space (s.run d (fun _ => 1) zs) =
      (zs.map Step.weight).prod * (s.finish d zs).space.card / s.space.card := by
  unfold finE
  congr 1
  simpa using s.branch d zs h (fun _ => 1)

end State

/-! Moving a report past other steps. At a slot which is now virtual,
the test on the old label is removed from the list constraints. These
identities apply once the corresponding test on the virtual slot passes. -/

def ignoreSlot (i : V) (a : V → C → Bool) : V → C → Bool :=
  fun v c => if v = i then true else a v c

namespace Step

def after (i : V) : Step V C → Step V C
  | .skip => .skip
  | .erase j b w => .erase j (ignoreSlot i b) w

def virtualize (a : V → C → Bool) : Step V C → V → C → Bool
  | .skip => a
  | .erase j _ _ => ignoreSlot j a

omit [Fintype V] [DecidableEq C] in
lemma weight_after (z : Step V C) : (z.after i).weight = z.weight := by cases z <;> rfl

end Step

namespace State

variable (s : State V C)

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
lemma ext {s u : State V C} (hg : s.graph = u.graph) (hl : s.palette = u.palette) :
    s = u := by
  obtain ⟨g, ag, l⟩ := s
  obtain ⟨k, ak, m⟩ := u
  change g = k at hg
  change l = m at hl
  subst k m
  rw [Subsingleton.elim ag ak]

omit [Fintype V] [DecidableEq C] in
lemma swap (w : ℝ) (z : Step V C) :
    (s.next d (.erase i a w)).next d (z.after i) =
      (s.next d z).next d (.erase i (z.virtualize a) w) := by
  cases z with
  | skip => rfl
  | erase j b w' =>
    apply ext
    · apply SimpleGraph.ext
      funext u v
      apply propext
      simp only [next, Step.after, Step.virtualize, isolate_adj]
      tauto
    · funext v
      ext c
      simp only [next, Step.after, Step.virtualize, lists, ignoreSlot]
      split_ifs <;> simp [mem_filter]
      tauto

omit [Fintype V] [DecidableEq C] in
/-- Moving a final report to the beginning of an arbitrary suffix
preserves the entire residual problem. -/
theorem insert_finish (w : ℝ) (zs : List (Step V C)) :
    s.finish d (.erase i a w :: zs.map (Step.after i)) =
      s.finish d (zs ++ [.erase i (zs.foldl Step.virtualize a) w]) := by
  induction zs generalizing s a with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.cons_append, List.foldl_cons, finish]
    rw [s.swap i d a w z]
    exact ih (z.virtualize a) (s.next d z)

/-- At a crossed erasure the marked report may forbid one colour at the
crossed centre if adjacent. A positive prescription there is excluded. -/
def crosses (z : Step V C) : Prop :=
  match z with
  | .skip => True
  | .erase j _ _ => j ≠ i ∧ ((∀ c ∈ s.palette j, a j c = true) ∨
      (s.graph.Adj j i ∧ ∃ b, ∀ c ∈ s.palette j, c ≠ b → a j c = true))

def insertable (s : State V C) (i : V) (d : C) (a : V → C → Bool) :
    List (Step V C) → Prop
  | [] => True
  | z :: zs => s.crosses i a z ∧ (s.next d z).insertable i d (z.virtualize a) zs

lemma allowed_after (w : ℝ) (z : Step V C) (hz : s.allowed z) (h : s.crosses i a z) :
    (s.next d (.erase i a w)).allowed (z.after i) := by
  cases z with
  | skip => trivial
  | erase j b w' =>
    let _ := s.adj
    exact spare_preserved s.graph s.palette i d a h.1 h.2 (s := 1) hz

/-- The positive spare needed for the lift count is preserved through
the inserted order by the local crossing condition. -/
theorem inserted_tail_valid (w : ℝ) (zs : List (Step V C))
    (hc : s.insertable i d a zs)
    (hlast : s.valid d (zs ++ [.erase i (zs.foldl Step.virtualize a) w])) :
    (s.next d (.erase i a w)).valid d (zs.map (Step.after i)) := by
  induction zs generalizing s a with
  | nil => trivial
  | cons z zs ih =>
    rw [insertable] at hc
    rw [List.cons_append, valid, List.foldl_cons] at hlast
    rw [List.map_cons, valid, s.swap i d a w z]
    exact ⟨s.allowed_after i d a w z hlast.1 hc.1, ih _ _ hc.2 hlast.2⟩

/-- Equality for every test function of the final labels, with no
identification of the two conditional laws of the hidden original labels. -/
theorem insert_branch (w : ℝ) (zs : List (Step V C))
    (hi : s.allowed (.erase i a w)) (hc : s.insertable i d a zs)
    (hlast : s.valid d (zs ++ [.erase i (zs.foldl Step.virtualize a) w]))
    (f : (V → C) → ℝ) :
    finE s.space (s.run d f (.erase i a w :: zs.map (Step.after i))) =
      finE s.space (s.run d f (zs ++ [.erase i (zs.foldl Step.virtualize a) w])) := by
  have hfirst : s.valid d (.erase i a w :: zs.map (Step.after i)) :=
    ⟨hi, s.inserted_tail_valid i d a w zs hc hlast⟩
  have hm : Step.weight ∘ Step.after (C := C) i = Step.weight := funext (Step.weight_after i)
  unfold finE
  rw [s.branch d _ hfirst, s.branch d _ hlast, s.insert_finish i d a w zs]
  simp only [List.map_cons, List.map_map, hm, List.prod_cons, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, mul_one, Step.weight]
  rw [mul_comm w]

end State

/-- A slot can be unchecked, checked for emptiness, or tested for
equality or inequality to a given colour. -/
inductive Test (C : Type*) where
  | any
  | empty
  | require (c : C)
  | forbid (c : C)

namespace Test

def check : Test C → Option C → Bool
  | .any, _ => true
  | .empty, x => x.isNone
  | .require c, x => decide (x = some c)
  | .forbid c, x => decide (x ≠ some c)

def virtualSlot : Test C → Option C
  | .forbid c => some c
  | _ => none

def movable : Test C → Prop
  | .any | .forbid _ => True
  | _ => False

omit [Fintype V] [DecidableEq V] in
lemma exchange {p q : Test C} (hp : p.movable) (hq : q.movable) :
    p.check q.virtualSlot = true ↔ q.check p.virtualSlot = true := by
  cases p <;> cases q <;> simp_all [check, movable, virtualSlot, ne_comm]

end Test

inductive Raw (V C : Type*) where
  | skip
  | erase (i : V) (tests : V → Test C) (weight : ℝ)

namespace Raw

def real (b : V → Test C) : V → C → Bool := fun v c => (b v).check (some c)

def passes : Raw V C → Raw V C → Prop
  | .erase j b _, .erase k e _ => (e j).check (b k).virtualSlot = true
  | _, _ => True

def canCross : Raw V C → Raw V C → Prop
  | .erase j b _, .erase k e _ => (e j).movable ∧ (b k).movable
  | _, _ => True

omit [Fintype V] [DecidableEq V] in
theorem virtual_exchange (r : Raw V C) (zs : List (Raw V C))
    (h : ∀ z ∈ zs, canCross z r) (hp : (zs ++ [r]).Pairwise passes) :
    (r :: zs).Pairwise passes := by
  rw [List.pairwise_append] at hp
  refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp.1⟩
  have h1 := hp.2.2 z hz r (by simp)
  have h2 := h z hz
  cases z <;> cases r <;> try trivial
  exact (Test.exchange h2.1 h2.2).mp h1

/-- On a branch passing the virtual tests, the only constraints left
to apply to colourings are the tests on real slots. -/
def prepare : List (Raw V C) → List (Step V C)
  | [] => []
  | .skip :: zs => .skip :: prepare zs
  | .erase j b w :: zs => .erase j (real b) w :: (prepare zs).map (Step.after j)

omit [Fintype V] [DecidableEq C] in
lemma fold_after (zs : List (Step V C)) :
    (zs.map (Step.after i)).foldl Step.virtualize (ignoreSlot i a) =
      ignoreSlot i (zs.foldl Step.virtualize a) := by
  induction zs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hv : (z.after i).virtualize (ignoreSlot i a) = ignoreSlot i (z.virtualize a) := by
      cases z with
      | skip => rfl
      | erase j b w =>
        funext v c
        simp only [Step.after, Step.virtualize, ignoreSlot]
        split_ifs <;> rfl
    rw [hv, ih]

omit [Fintype V] in
lemma prepare_last (zs : List (Raw V C)) (b : V → Test C) (w : ℝ) :
    prepare (zs ++ [.erase i b w]) =
      prepare zs ++ [.erase i ((prepare zs).foldl Step.virtualize (real b)) w] := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | skip => simp only [List.cons_append, prepare, ih, List.foldl_cons, Step.virtualize]
    | erase j e v =>
      simp only [List.cons_append, prepare, ih, List.foldl_cons, Step.virtualize,
        List.map_append, List.map_cons, List.map_nil, Step.after, fold_after]

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- A fixed insertion position determines the prefix length. Hence the
original raw reports can be recovered even if a virtual test disappears
from the corresponding prepared list constraints. -/
lemma recover {p q u v : List (Raw V C)} {r s : Raw V C}
    (h : p.length = q.length) (he : p ++ r :: u = q ++ s :: v) :
    p = q ∧ r = s ∧ u = v := by
  induction p generalizing q with
  | nil =>
    have hq : q = [] := List.length_eq_zero_iff.mp h.symm
    subst q
    simpa using he
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨hp, hrs, huv⟩ := ih h he.2
      exact ⟨congrArg₂ List.cons he.1 hp, hrs, huv⟩

/-- Raw insertion for a suffix started in state `s`. The local hypotheses
are on the original order, together with spare at the new first centre.
All virtual tests, the final list problem and the joint mass of each final
assignment are preserved. -/
theorem insert (s : State V C) (zs : List (Raw V C)) (b : V → Test C) (w : ℝ)
    (hm : ∀ z ∈ zs, canCross z (.erase i b w))
    (hp : (zs ++ [Raw.erase i b w]).Pairwise passes)
    (hi : s.allowed (.erase i (real b) w))
    (hc : s.insertable i d (real b) (prepare zs))
    (hlast : s.valid d (prepare (zs ++ [.erase i b w]))) :
    (Raw.erase i b w :: zs).Pairwise passes ∧
    s.valid d (prepare (.erase i b w :: zs)) ∧
    s.finish d (prepare (.erase i b w :: zs)) = s.finish d (prepare (zs ++ [.erase i b w])) ∧
    ∀ f, finE s.space (s.run d f (prepare (.erase i b w :: zs))) =
      finE s.space (s.run d f (prepare (zs ++ [.erase i b w]))) := by
  rw [prepare_last] at hlast ⊢
  rw [prepare]
  exact ⟨virtual_exchange _ zs hm hp, ⟨hi, s.inserted_tail_valid i d _ w _ hc hlast⟩,
    s.insert_finish i d _ w _, s.insert_branch i d _ w _ hi hc hlast⟩

end Raw

end

end Endpoint.Erasure




