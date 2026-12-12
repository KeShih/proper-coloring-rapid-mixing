import Endpoint.Erasure
import Endpoint.Reports

/-! # The four report families as an erasure kernel

The index set is independent of the assignment and of the order. Invalid
indices have weight zero. At a fixed center we evaluate tests on virtual
slots first, then impose the tests on real slots as unary list constraints.
-/

noncomputable section

namespace Endpoint.ReportLaw

open Finset ColoringFiveQuarters Endpoint.Erasure Endpoint.Reports

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Base, empty-slot test, or a color with positive and negative positions.
The Boolean tag distinguishes a pair (`true`) from an exact record (`false`). -/
abbrev Index (V C : Type*) := Unit ⊕ V ⊕ C × Bool × Finset V × Finset V

def named (c : C) (P N : Finset V) (v : V) : Test C :=
  if v ∈ P then .require c else if v ∈ N then .forbid c else .any

def tests : Index V C → V → Test C
  | .inl _ => fun _ => .any
  | .inr (.inl j) => fun v => if v = j then .empty else .any
  | .inr (.inr (c, _, P, N)) => named c P N

def sizeOK (b : Bool) (k : ℕ) : Prop := if b then k = 2 else 2 ≤ k

instance (b : Bool) (k : ℕ) : Decidable (sizeOK b k) := by
  unfold sizeOK
  split <;> infer_instance

def coeff (b : Bool) (n k l : ℕ) : ℝ :=
  if b then pairWeight n l else exactWeight n k l

variable [Fintype C] (s : Finset V)

def weight : Index V C → ℝ
  | .inl _ => (Fintype.card C - s.card : ℕ)
  | .inr (.inl j) => if j ∈ s then 1 else 0
  | .inr (.inr (_, b, P, N)) =>
    if sizeOK b P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N
    then coeff b s.card P.card N.card else 0

omit [DecidableEq C] in
lemma weight_nonneg (y : Index V C) : 0 ≤ weight s y := by
  rcases y with _ | j | ⟨c,b,P,N⟩
  · exact Nat.cast_nonneg _
  · simp only [weight]; split <;> norm_num
  · simp only [weight, coeff]
    split_ifs
    · apply pairWeight_nonneg
    · apply exactWeight_nonneg
    · exact le_rfl

variable [Fintype V] (x : V → Option C)

def mass (y : Index V C) : ℝ :=
  if ∀ v, (tests y v).check (x v) = true then weight s y else 0

omit [Fintype C] [Fintype V] in
private lemma named_iff (c : C) (P N : Finset V) :
    (P ⊆ s ∧ N ⊆ s ∧ Disjoint P N) ∧ (∀ v, (named c P N v).check (x v) = true) ↔
      P ⊆ holders s x c ∧ N ⊆ nonholders s x c := by
  constructor
  · rintro ⟨⟨hp,hn,hd⟩,h⟩
    constructor
    · intro v hv
      exact mem_filter.mpr ⟨hp hv, by simpa [named, hv, Test.check] using h v⟩
    · intro v hv
      have hv' := disjoint_left.mp hd.symm hv
      exact mem_filter.mpr ⟨hn hv, by simpa [named, hv', hv, Test.check] using h v⟩
  · rintro ⟨hp, hn⟩
    refine ⟨⟨hp.trans (filter_subset _ _), hn.trans (filter_subset _ _),
      disjoint_left.mpr fun v hv hv' =>
        (mem_filter.mp (hn hv')).2 (mem_filter.mp (hp hv)).2⟩, ?_⟩
    intro v
    by_cases hv : v ∈ P
    · simp [named, hv, Test.check, (mem_filter.mp (hp hv)).2]
    by_cases hn' : v ∈ N
    · simp [named, hv, hn', Test.check, (mem_filter.mp (hn hn')).2]
    · simp [named, hv, hn', Test.check]

private lemma named_mass (c : C) (b : Bool) :
    (∑ P : Finset V, ∑ N : Finset V,
      mass s x (.inr (.inr (c,b,P,N)))) =
    ∑ P ∈ (holders s x c).powerset with sizeOK b P.card,
      ∑ N ∈ (nonholders s x c).powerset, coeff b s.card P.card N.card := by
  let A := (holders s x c).powerset.filter fun P => sizeOK b P.card
  let B := (nonholders s x c).powerset
  have ha : A = univ.filter fun P => P ∈ A := by ext; simp
  have hb : B = univ.filter fun N => N ∈ B := by ext; simp
  change _ = ∑ P ∈ A, ∑ N ∈ B, _
  rw [ha, hb, sum_filter]
  apply sum_congr rfl
  intro P _
  rw [sum_filter]
  by_cases hp : P ∈ A
  · rw [if_pos hp]
    apply sum_congr rfl
    intro N _
    obtain ⟨hP, hk⟩ := mem_filter.mp hp
    have hPs := mem_powerset.mp hP
    have he := and_comm.trans (named_iff s x c P N)
    simp only [mass, tests, weight, hk, true_and, ← ite_and, he, hPs, B, mem_powerset]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro N _
    unfold mass
    split
    · rename_i h
      rw [weight]
      apply if_neg
      rintro ⟨hk, hs⟩
      exact hp (mem_filter.mpr ⟨mem_powerset.mpr ((named_iff s x c P N).mp ⟨hs,h⟩).1, hk⟩)
    · rfl

private lemma empty_mass :
    (∑ j, mass s x (.inr (.inl j))) = ((emptySlots s x).card : ℝ) := by
  have heq : emptySlots s x = univ.filter fun j => j ∈ emptySlots s x := by ext; simp
  rw [heq, ← sum_boole]
  apply sum_congr rfl
  intro j _
  have he : (∀ v, (tests (.inr (.inl j) : Index V C) v).check (x v) = true) ↔
      x j = none := by
    constructor
    · intro h
      simpa [tests, Test.check] using h j
    · intro h v
      by_cases hv : v = j <;> simp [tests, hv, h, Test.check]
  simp only [mass, he, weight, emptySlots, mem_filter]
  split_ifs <;> tauto

set_option maxHeartbeats 2000000 in
/-- Raw normalization on the fixed space of all indices. -/
theorem mass_sum (hs : s.card ≤ Fintype.card C) :
    ∑ y, mass s x y = ((legal s x).card : ℝ) := by
  rw [← normalization s x hs]
  unfold totalMass
  simp only [Index, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Fintype.sum_bool, named_mass, empty_mass]
  rw [← add_assoc]
  congr 1
  · simp [mass, tests, Test.check, weight]
  · apply sum_congr rfl
    intro c _
    have h : ((holders s x c).powerset.filter fun P => P.card = 2) =
        (holders s x c).powersetCard 2 := by
      ext
      simp
    simp only [sizeOK, coeff, if_true, Bool.false_eq_true, if_false, h, pairMass,
      exactMass, partition_card]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (i : V)

/-- The current graph retains precisely the real neighbors of a live center.
The other original slots have their previously recorded virtual values. -/
def slots (σ : V → C) (v : V) : Option C :=
  if G.Adj i v then some (σ v) else x v

def realTests (y : Index V C) (v : V) (c : C) : Bool :=
  if G.Adj i v then (tests y v).check (some c) else true

def gated (y : Index V C) : ℝ :=
  if ∀ v, ¬ G.Adj i v → (tests y v).check (x v) = true then weight s y else 0

omit [Fintype V] [DecidableEq V] in
private lemma legal_iff (c : C) :
    c ∈ legal s x ↔ ∀ v ∈ s, x v ≠ some c := by
  simp [legal, holders, card_eq_zero, eq_empty_iff_forall_notMem]

lemma avail_eq (hr : G.neighborFinset i ⊆ s)
    (hl : L i = legal (s \ G.neighborFinset i) x) (σ : V → C) :
    avail G L σ i = legal s (slots x G i σ) := by
  ext c
  rw [avail, mem_filter, hl, legal_iff, legal_iff]
  constructor
  · rintro ⟨hv,hn⟩ v hvs
    by_cases h : G.Adj i v
    · simpa [slots,h] using hn v h
    · simpa [slots,h] using hv v (by simp [hvs,h])
  · intro h
    constructor
    · intro v hv
      obtain ⟨hvs,hvn⟩ := mem_sdiff.mp hv
      have hn : ¬ G.Adj i v := by simpa using hvn
      simpa [slots,hn] using h v hvs
    · intro v hv
      simpa [slots,hv] using h v (hr (by simpa using hv))

lemma gated_mass (σ : V → C) (y : Index V C) :
    (if eligible i (realTests G i y) σ then gated s x G i y else 0) =
      mass s (slots x G i σ) y := by
  have he : (eligible i (realTests G i y) σ ∧
      ∀ v, ¬ G.Adj i v → (tests y v).check (x v) = true) ↔
      ∀ v, (tests y v).check (slots x G i σ v) = true := by
    constructor
    · rintro ⟨he,hv⟩ v
      by_cases h : G.Adj i v
      · simpa [realTests,slots,h] using he v h.ne.symm
      · simpa [slots,h] using hv v h
    · intro h
      constructor
      · intro v _
        by_cases hv : G.Adj i v
        · simpa [slots,realTests,hv] using h v
        · simp [realTests,hv]
      · intro v hv
        simpa [slots,hv] using h v
  simp only [mass, gated, ← ite_and, he]

/-- Probability of an actual raw index. -/
def chance (y : Index V C) (σ : V → C) : ℝ :=
  probability G L i (realTests G i y) (gated s x G i y) σ

lemma chance_eq (σ : V → C) (y : Index V C) :
    chance s x G L i y σ = mass s (slots x G i σ) y / (availCard G L σ i : ℝ) := by
  rw [chance, probability, ← gated_mass, ite_div, zero_div]

lemma chance_nonneg (σ : V → C) (y : Index V C) : 0 ≤ chance s x G L i y σ := by
  rw [chance_eq]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  unfold mass
  split
  · apply weight_nonneg
  · exact le_rfl

theorem chance_sum (hs : s.card ≤ Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = legal (s \ G.neighborFinset i) x) {σ : V → C} (hσ : σ ∈ Ω G L) :
    ∑ y, chance s x G L i y σ = 1 := by
  apply probability_sum G L i (realTests G i) (gated s x G i) hσ
  simp only [gated_mass, mass_sum s _ hs, availCard, avail_eq s x G L i hr hl]

lemma spare (hs : s.card < Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = legal (s \ G.neighborFinset i) x) : G.degree i < (L i).card := by
  have h := card_sdiff_add_card_eq_card hr
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h
  rw [hl, legal_count _ _ (by omega)]
  omega

theorem uniform_child (hs : s.card < Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = legal (s \ G.neighborFinset i) x) (d : C) (y : Index V C)
    (f : (V → C) → ℝ) :
    finE (Ω G L) (fun σ => chance s x G L i y σ * f (project i d σ)) =
      finE (Ω G L) (chance s x G L i y) *
        finE (child G L i d (realTests G i y)) f :=
  conditional_uniform G L i d _ (spare s x G L i hs hr hl) _ f

/-! ## Surviving slots and crossings -/

/-- Does the record pin this position? -/
def pins (y : Index V C) (v : V) : Prop := ∃ c, tests y v = .require c

omit [Fintype C] [Fintype V] [DecidableEq V] in
private lemma movable_of_real {p : Test C} {c : C}
    (h : p.check (some c) = true) (hn : ¬ ∃ b, p = .require b) : p.movable := by
  cases p <;> simp_all [Test.check, Test.movable]

lemma movable_survivor {y : Index V C} {σ : V → C} (h : chance s x G L i y σ ≠ 0)
    {j : V} (hj : G.Adj i j) (hn : ¬ pins y j) : (tests y j).movable := by
  have he : eligible i (realTests G i y) σ := by
    by_contra he
    simp [chance, probability, he] at h
  exact movable_of_real (c := σ j) (by simpa [realTests,hj] using he j hj.ne.symm) hn

omit [Fintype C] [Fintype V] [DecidableEq V] in
private lemma movable_check {p : Test C} (hp : p.movable) (c : C) :
    p.check (some c) = true ↔ p.virtualSlot ≠ some c := by
  cases p <;> simp_all [Test.movable, Test.check, Test.virtualSlot, ne_comm]

/-- A neighbor that survives a positive-probability report has exactly the
palette obtained by reading the new virtual slot. The other virtual slots
stay fixed. -/
lemma survivor_palette (d : C) {y : Index V C} {σ : V → C}
    (h : chance s x G L i y σ ≠ 0) {j : V} (hj : G.Adj i j) (hn : ¬ pins y j)
    (t : Finset V) (z : V → Option C)
    (hr : G.neighborFinset j ⊆ t)
    (hl : L j = legal (t \ G.neighborFinset j) z) :
    lists L i d (realTests G i y) j =
      legal (t \ (isolate G i).neighborFinset j)
        (Function.update z i (tests y j).virtualSlot) := by
  have hm := movable_survivor s x G L i h hj hn
  have hi : i ∈ t := hr (by simpa using hj.symm)
  ext c
  rw [lists, if_neg hj.ne.symm, mem_filter, hl, legal_iff, legal_iff,
    realTests, if_pos hj, movable_check hm]
  constructor
  · rintro ⟨hl',ht⟩ v hv
    by_cases hv' : v = i
    · simpa [hv'] using ht
    rw [Function.update_of_ne hv']
    apply hl' v
    simpa [isolate_adj,hj.ne.symm,hv'] using hv
  · intro hp
    constructor
    · intro v hv
      have hv' : v ≠ i := by
        rintro rfl
        exact (mem_sdiff.mp hv).2 (by simpa using hj.symm)
      have h' := hp v (by simpa [isolate_adj,hj.ne.symm,hv'] using hv)
      simpa [hv'] using h'
    · simpa using hp i (by simp [hi,isolate_adj])

/-- The marked report is a base or pair report with no positive prescription
on the crossed center. -/
def unpinnedPair (z : Index V C) (j : V) : Prop :=
  match z with
  | .inl _ => True
  | .inr (.inr (_, true, P, _)) => j ∉ P
  | _ => False

omit [Fintype V] [Fintype C] [DecidableEq C] in
lemma pair_movable {z : Index V C} {j : V} (h : unpinnedPair z j) :
    (tests z j).movable := by
  rcases z with _ | _ | ⟨c,_ | _,P,N⟩
  · trivial
  · contradiction
  · contradiction
  · change j ∉ P at h
    simp only [tests, named, if_neg h]
    split <;> trivial

/-- At adjacent centers, if the older record left the marked site unpinned
and the marked pair has real positives, the virtual tests commute. -/
theorem conflict {y z : Index V C} {σ : V → C} (h : chance s x G L i y σ ≠ 0)
    {j : V} (hj : G.Adj i j) (hn : ¬ pins y j) (hz : unpinnedPair z i) (t : Finset V) :
    Raw.canCross (.erase i (tests y) (weight s y)) (.erase j (tests z) (weight t z)) ∧
    (Raw.passes (.erase i (tests y) (weight s y)) (.erase j (tests z) (weight t z)) ↔
      Raw.passes (.erase j (tests z) (weight t z)) (.erase i (tests y) (weight s y))) := by
  have hy := movable_survivor s x G L i h hj hn
  have hm := pair_movable hz
  exact ⟨⟨hm,hy⟩,Test.exchange hm hy⟩

/-- A later report with positive probability passed every virtual test.
In particular the fixed weight, including its original degree, is unchanged. -/
lemma passes_virtual {y : Index V C} {σ : V → C} (h : chance s x G L i y σ ≠ 0) :
    gated s x G i y = weight s y ∧
      ∀ v, ¬ G.Adj i v → (tests y v).check (x v) = true := by
  have hgate : gated s x G i y ≠ 0 := by
    intro he
    simp [chance, probability, he] at h
  unfold gated at hgate ⊢
  split
  · exact ⟨rfl, by assumption⟩
  · rename_i hfail
    exact (hgate (if_neg hfail)).elim

/-- Both crossed virtual checks, derived from the two actual report choices
in the original order. The graph at the later step need not be the graph
immediately after the earlier step. -/
theorem both_checks {y z : Index V C} {σ τ : V → C} (h : chance s x G L i y σ ≠ 0)
    {j : V} (hj : G.Adj i j) (hn : ¬ pins y j) (hz : unpinnedPair z i)
    (t : Finset V) (u : V → Option C) (K : SimpleGraph V) [DecidableRel K.Adj]
    (M : V → Finset C) (hi : ¬ K.Adj j i) (hu : u i = (tests y j).virtualSlot)
    (hlast : chance t u K M j z τ ≠ 0) :
    Raw.passes (.erase i (tests y) (weight s y)) (.erase j (tests z) (weight t z)) ∧
    Raw.passes (.erase j (tests z) (weight t z)) (.erase i (tests y) (weight s y)) := by
  have hp := (passes_virtual t u K M j hlast).2 i hi
  rw [hu] at hp
  exact ⟨hp, (conflict s x G L i h hj hn hz t).2.mp hp⟩

omit [Fintype C] [Fintype V] in
private lemma movable_restriction {z : Index V C} {j : V}
    (hm : G.Adj i j → (tests z j).movable) :
    (∀ c ∈ L j, realTests G i z j c = true) ∨
      (G.Adj j i ∧ ∃ b, ∀ c ∈ L j, c ≠ b → realTests G i z j c = true) := by
  by_cases hj : G.Adj i j
  · specialize hm hj
    cases he : tests z j with
    | any => left; simp [realTests,hj,he,Test.check]
    | forbid c =>
      right
      exact ⟨hj.symm,c,fun b _ hbc => by simp [realTests,hj,he,Test.check,hbc]⟩
    | empty | require => simp [he, Test.movable] at hm
  · left; simp [realTests,hj]

omit [Fintype C] [Fintype V] in
/-- The local condition used for the inserted order in §3.3. -/
lemma pair_crosses {z : Index V C} {j : V} (hj : j ≠ i) (hz : unpinnedPair z j)
    (a : V → C → Bool) (w : ℝ) :
    (State.mk G inferInstance L).crosses i (realTests G i z) (.erase j a w) :=
  ⟨hj, movable_restriction G L i (fun _ => pair_movable hz)⟩

/-- The local spare condition follows from survival of the actual report. -/
theorem survivor_spare (d : C) {y : Index V C} {σ : V → C}
    (h : chance s x G L i y σ ≠ 0) {j : V} (hj : j ≠ i) (hn : ¬ pins y j)
    {k : ℕ} (hk : G.degree j + k ≤ (L j).card) :
    (isolate G i).degree j + k ≤ (lists L i d (realTests G i y) j).card :=
  spare_preserved G L i d _ hj (movable_restriction G L i
    (fun hij => movable_survivor s x G L i h hij hn)) hk

/-- The single-step factor in (8) for an index selected at this center. -/
theorem fixed_weight_mass (hs : s.card < Fintype.card C) (hr : G.neighborFinset i ⊆ s)
    (hl : L i = legal (s \ G.neighborFinset i) x) (d : C)
    {y : Index V C} {σ : V → C} (h : chance s x G L i y σ ≠ 0) :
    finE (Ω G L) (chance s x G L i y) =
      weight s y * (child G L i d (realTests G i y)).card / (Ω G L).card := by
  unfold chance
  rw [(passes_virtual s x G L i h).1]
  exact report_mass G L i d _ (spare s x G L i hs hr hl) _

/-- A genuine report tests only original neighbors. -/
lemma outside {y : Index V C} {σ : V → C} (h : chance s x G L i y σ ≠ 0)
    {j : V} (hj : j ∉ s) : tests y j = .any := by
  have hw : weight s y ≠ 0 := by
    intro he
    simp [chance_eq, mass, he] at h
  rcases y with _ | v | ⟨c,b,P,N⟩
  · rfl
  · have hne : j ≠ v := by
      rintro rfl
      simp [weight,hj] at hw
    simp [tests,hne]
  · rw [weight] at hw
    split at hw
    · rename_i hv
      have hp : j ∉ P := fun h' => hj (hv.2.1 h')
      have hn : j ∉ N := fun h' => hj (hv.2.2.1 h')
      simp [tests,named,hp,hn]
    · contradiction

theorem nonadjacent_checks {y z : Index V C} {σ τ : V → C} (h : chance s x G L i y σ ≠ 0)
    {j : V} (t : Finset V) (u : V → Option C) (K : SimpleGraph V) [DecidableRel K.Adj]
    (M : V → Finset C) (hlast : chance t u K M j z τ ≠ 0) (hj : j ∉ s) (hi : i ∉ t) :
    Raw.canCross (.erase i (tests y) (weight s y)) (.erase j (tests z) (weight t z)) ∧
    Raw.passes (.erase i (tests y) (weight s y)) (.erase j (tests z) (weight t z)) ∧
    Raw.passes (.erase j (tests z) (weight t z)) (.erase i (tests y) (weight s y)) := by
  simp [Raw.canCross, Raw.passes, outside s x G L i h hj, outside t u K M j hlast hi,
    Test.check, Test.movable]

end Endpoint.ReportLaw
