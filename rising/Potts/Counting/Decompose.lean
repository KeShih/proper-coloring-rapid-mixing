import Potts.Counting.Basic

/-! # The tiny-edge decomposition (outer 01 §1; COUNT.md §3, first paragraph)

Input: a simple graph `G`, lists `A`, factors `β e ∈ [0,1]` on the edges with
`Σ_{e ∋ i} (1 - β e) ≤ |A i|` (`0 ≤ effSpare`), and `0 < η` with
`η (Δ + 2) ≤ 1`. Tiny edges are `β e < η` (`tinyGraph`, `tinyEdges`).

* Integrality gives `d_F(i) ≤ |A i|` (`tinyDeg_le_card`); at a tight site the
  soft penalty is at most `η d_F(i)` (`tight_soft_penalty_le`).
* `removedEdges`: the non-tiny edges touching a tight site. They are set to
  factor one (`modFactor`), i.e. deleted (`retainedGraph`). All removed
  factors are positive and their total penalty is at most `2 m η`.
* Assignment-wise `(1 - 2mη) pw G β' A x ≤ pw G β A x ≤ pw G β' A x`, for every
  `x` (zero-weight assignments included); effective spares do not decrease.
* A site whose tiny component is all tight (`AllTight`) has only tiny retained
  edges, all inside its tiny component, and `|A i| = deg_{G'} i`. Every other
  tiny component has a loose site, and a retained non-tiny edge has two loose
  ends and factor at least `η`. With the modified factors, every non-tiny edge
  at a tight site has factor one (`modFactor_neutral`): this is the form of the
  hypothesis used by the repair bound.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weierstrass product inequality: `1 - Σ (1 - a_i) ≤ Π a_i` for `a_i ∈ [0,1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, (1 - a i) ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have hs := ih (fun i hi => ha i (mem_insert_of_mem hi))
    obtain ⟨hj0, hj1⟩ := ha j (mem_insert_self j s)
    have hS0 : 0 ≤ ∑ i ∈ s, (1 - a i) :=
      sum_nonneg fun i hi => by linarith [(ha i (mem_insert_of_mem hi)).2]
    nlinarith [mul_nonneg hj0 (by linarith : 0 ≤ ∏ i ∈ s, a i - (1 - ∑ i ∈ s, (1 - a i))),
      mul_nonneg (by linarith : 0 ≤ 1 - a j) hS0]

section Decomposition

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (A : V → Finset ℕ)

/-- The removed edges: non-tiny edges touching a tight site. -/
def removedEdges : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => η ≤ β e ∧ ∃ i ∈ e, Tight G β η A i)

/-- The modified factors `β'`: one on the removed edges, `β` elsewhere. -/
def modFactor (e : Sym2 V) : ℝ := if e ∈ removedEdges G β η A then 1 else β e

/-- The retained graph `G'` (the removed edges deleted). -/
def retainedGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ removedEdges G β η A
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

instance : DecidableRel (retainedGraph G β η A).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ s(u, v) ∉ removedEdges G β η A) Iff.rfl

/-- The tiny component of `i` consists of tight sites. -/
def AllTight (i : V) : Prop := ∀ j, (tinyGraph G β η).Reachable i j → Tight G β η A j

variable {G β η A}

@[simp] theorem retainedGraph_adj {u v : V} :
    (retainedGraph G β η A).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ removedEdges G β η A := Iff.rfl

theorem mem_removedEdges_mk {u v : V} :
    s(u, v) ∈ removedEdges G β η A ↔
      G.Adj u v ∧ η ≤ β s(u, v) ∧ (Tight G β η A u ∨ Tight G β η A v) := by
  simp only [removedEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.mem_iff]
  constructor
  · rintro ⟨h1, h2, i, hi, hT⟩
    rcases hi with rfl | rfl
    exacts [⟨h1, h2, Or.inl hT⟩, ⟨h1, h2, Or.inr hT⟩]
  · rintro ⟨h1, h2, hT | hT⟩
    exacts [⟨h1, h2, u, Or.inl rfl, hT⟩, ⟨h1, h2, v, Or.inr rfl, hT⟩]

theorem tinyGraph_edgeFinset : (tinyGraph G β η).edgeFinset = tinyEdges G β η := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_tinyEdges_mk]

/-- At a tight site the soft penalty is at most `η d_F(i)`. -/
theorem tight_soft_penalty_le {i : V} (hspare : 0 ≤ effSpare G β A i) (hi : Tight G β η A i) :
    ∑ w ∈ (G.neighborFinset i).filter (fun w => η ≤ β s(i, w)), (1 - β s(i, w)) ≤
      η * tinyDeg G β η i := by
  have h := soft_penalty_le (η := η) hspare
  have hc : ((A i).card : ℝ) = tinyDeg G β η i := by exact_mod_cast hi
  rw [hc] at h
  calc _ ≤ (tinyDeg G β η i : ℝ) - (1 - η) * tinyDeg G β η i := h
    _ = η * tinyDeg G β η i := by ring

/-- The total removed penalty is at most `2 |F| η`. -/
theorem removed_penalty_le_tiny (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 ≤ η)
    (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) :
    ∑ e ∈ removedEdges G β η A, (1 - β e) ≤ 2 * (tinyEdges G β η).card * η := by
  classical
  set R := removedEdges G β η A
  set T := univ.filter (Tight G β η A)
  have hf : ∀ e ∈ G.edgeFinset, 0 ≤ 1 - β e := fun e he => by linarith [hβ1 e he]
  have step1 : ∑ e ∈ R, (1 - β e) ≤ ∑ e ∈ R, ∑ i ∈ T, if i ∈ e then (1 - β e) else 0 := by
    apply sum_le_sum
    intro e he
    obtain ⟨heG, -, i, hie, hiT⟩ := mem_filter.1 he
    calc 1 - β e = (if i ∈ e then (1 - β e) else 0) := (if_pos hie).symm
      _ ≤ ∑ j ∈ T, if j ∈ e then (1 - β e) else 0 :=
        single_le_sum (f := fun j => if j ∈ e then (1 - β e) else 0)
          (fun j _ => by split_ifs; exacts [hf e heG, le_rfl]) (mem_filter.2 ⟨mem_univ _, hiT⟩)
  rw [sum_comm] at step1
  have step2 : ∀ i ∈ T, ∑ e ∈ R, (if i ∈ e then (1 - β e) else 0) ≤ η * tinyDeg G β η i := by
    intro i hi
    have hiT : Tight G β η A i := (mem_filter.1 hi).2
    calc ∑ e ∈ R, (if i ∈ e then (1 - β e) else 0)
        ≤ ∑ e ∈ G.incidenceFinset i, (if η ≤ β e then 1 - β e else 0) := by
          rw [← sum_filter, ← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro e he
            obtain ⟨heR, hie⟩ := mem_filter.1 he
            obtain ⟨heG, hη', -⟩ := mem_filter.1 heR
            exact mem_filter.2 ⟨(SimpleGraph.mem_incidenceFinset _ _ _).2
              ⟨SimpleGraph.mem_edgeFinset.1 heG, hie⟩, hη'⟩
          · intro e he _
            exact hf e (G.incidenceFinset_subset i (mem_filter.1 he).1)
      _ = ∑ w ∈ (G.neighborFinset i).filter (fun w => η ≤ β s(i, w)), (1 - β s(i, w)) := by
          rw [sum_incidenceFinset (fun e => if η ≤ β e then 1 - β e else 0), sum_filter]
      _ ≤ η * tinyDeg G β η i := tight_soft_penalty_le (hspare i) hiT
  have step3 : ∑ i ∈ T, η * (tinyDeg G β η i : ℝ) ≤ ∑ i, η * (tinyDeg G β η i : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity
  have step4 : ∑ i, η * (tinyDeg G β η i : ℝ) = 2 * (tinyEdges G β η).card * η := by
    rw [← mul_sum]
    have := (tinyGraph G β η).sum_degrees_eq_twice_card_edges
    rw [tinyGraph_edgeFinset] at this
    have h' : ∑ i, (tinyDeg G β η i : ℝ) = 2 * (tinyEdges G β η).card := by
      exact_mod_cast this
    rw [h']; ring
  linarith [sum_le_sum step2]

/-- The total removed penalty is at most `2 m η`. -/
theorem removed_penalty_le (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 ≤ η)
    (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) :
    ∑ e ∈ removedEdges G β η A, (1 - β e) ≤ 2 * G.edgeFinset.card * η := by
  have h := removed_penalty_le_tiny (A := A) hspare hη hβ1
  have hc : ((tinyEdges G β η).card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  nlinarith

/-- Every removed factor is positive. -/
theorem pos_of_mem_removed (hη : 0 < η) {e : Sym2 V} (he : e ∈ removedEdges G β η A) :
    0 < β e :=
  lt_of_lt_of_le hη (mem_filter.1 he).2.1

theorem modFactor_mem_Icc (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ G.edgeFinset, 0 ≤ modFactor G β η A e ∧ modFactor G β η A e ≤ 1 := by
  intro e he
  unfold modFactor
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, hβ e he]

theorem le_modFactor (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) :
    ∀ e ∈ G.edgeFinset, β e ≤ modFactor G β η A e := by
  intro e he
  unfold modFactor
  split_ifs
  exacts [hβ1 e he, le_rfl]

/-- The modified product over the monochromatic edges skips the removed edges. -/
theorem prod_mono_modFactor (x : V → ℕ) :
    ∏ e ∈ mono G x, modFactor G β η A e =
      ∏ e ∈ (mono G x).filter (· ∉ removedEdges G β η A), β e := by
  rw [← prod_filter_mul_prod_filter_not (mono G x) (· ∈ removedEdges G β η A)]
  have h1 : ∏ e ∈ (mono G x).filter (· ∈ removedEdges G β η A), modFactor G β η A e = 1 :=
    prod_eq_one fun e he => if_pos (mem_filter.1 he).2
  have h2 : ∏ e ∈ (mono G x).filter (· ∉ removedEdges G β η A), modFactor G β η A e =
      ∏ e ∈ (mono G x).filter (· ∉ removedEdges G β η A), β e :=
    prod_congr rfl fun e he => if_neg (mem_filter.1 he).2
  rw [h1, h2, one_mul]

/-- Upper comparison, for every assignment. -/
theorem pw_le_pw_modFactor (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (x : V → ℕ) :
    pw G β A x ≤ pw G (modFactor G β η A) A x := by
  unfold pw
  split_ifs with hx
  · simp only [one_mul]
    apply prod_le_prod
    · intro e he; exact (hβ e (mono_subset x he)).1
    · intro e he; exact le_modFactor (fun e he => (hβ e he).2) e (mono_subset x he)
  · simp

/-- Lower comparison, for every assignment. -/
theorem pw_modFactor_le (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 ≤ η) (x : V → ℕ) :
    (1 - 2 * G.edgeFinset.card * η) * pw G (modFactor G β η A) A x ≤ pw G β A x := by
  unfold pw
  split_ifs with hx
  · simp only [one_mul]
    rw [prod_mono_modFactor, ← prod_filter_mul_prod_filter_not (mono G x)
      (· ∈ removedEdges G β η A)]
    set R := removedEdges G β η A
    have hQ : 0 ≤ ∏ e ∈ (mono G x).filter (· ∉ R), β e :=
      prod_nonneg fun e he => (hβ e (mono_subset x (mem_filter.1 he).1)).1
    have hf : ∀ e ∈ G.edgeFinset, 0 ≤ 1 - β e := fun e he => by linarith [(hβ e he).2]
    have hP : 1 - 2 * G.edgeFinset.card * η ≤ ∏ e ∈ (mono G x).filter (· ∈ R), β e := by
      have hR := removed_penalty_le (A := A) hspare hη (fun e he => (hβ e he).2)
      have hsub : ∑ e ∈ (mono G x).filter (· ∈ R), (1 - β e) ≤ ∑ e ∈ R, (1 - β e) :=
        sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.1 he).2)
          fun e he _ => hf e (mem_filter.1 he).1
      have hW := one_sub_sum_le_prod ((mono G x).filter (· ∈ R)) β
        (fun e he => hβ e (mono_subset x (mem_filter.1 he).1))
      linarith
    exact mul_le_mul_of_nonneg_right hP hQ
  · simp

/-- The same comparison for the partition functions over any set of assignments. -/
theorem sum_pw_bounds (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 ≤ η) (S : Finset (V → ℕ)) :
    (1 - 2 * G.edgeFinset.card * η) * ∑ x ∈ S, pw G (modFactor G β η A) A x ≤
        ∑ x ∈ S, pw G β A x ∧
      ∑ x ∈ S, pw G β A x ≤ ∑ x ∈ S, pw G (modFactor G β η A) A x := by
  refine ⟨?_, sum_le_sum fun x _ => pw_le_pw_modFactor hβ x⟩
  rw [mul_sum]
  exact sum_le_sum fun x _ => pw_modFactor_le hβ hspare hη x

/-- Effective spares do not decrease. -/
theorem effSpare_le_modFactor (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) (i : V) :
    effSpare G β A i ≤ effSpare G (modFactor G β η A) A i := by
  unfold effSpare
  have : ∑ e ∈ G.incidenceFinset i, (1 - modFactor G β η A e) ≤
      ∑ e ∈ G.incidenceFinset i, (1 - β e) :=
    sum_le_sum fun e he => by
      linarith [le_modFactor (A := A) (η := η) hβ1 e (G.incidenceFinset_subset i he)]
  linarith

theorem modFactor_lt_iff (hη1 : η ≤ 1) (e : Sym2 V) :
    modFactor G β η A e < η ↔ β e < η := by
  unfold modFactor
  split_ifs with hR
  · have := (mem_filter.1 hR).2.1
    constructor <;> intro h <;> linarith
  · exact Iff.rfl

theorem tinyDeg_modFactor (hη1 : η ≤ 1) (i : V) :
    tinyDeg G (modFactor G β η A) η i = tinyDeg G β η i := by
  simp only [tinyDeg, ← SimpleGraph.card_neighborFinset_eq_degree, tinyGraph_neighborFinset]
  congr 1
  exact filter_congr fun w _ => modFactor_lt_iff hη1 _

/-- The modification does not change the tiny graph. -/
theorem tinyGraph_modFactor (hη1 : η ≤ 1) : tinyGraph G (modFactor G β η A) η = tinyGraph G β η := by
  ext u v
  simp only [tinyGraph_adj, modFactor_lt_iff hη1]

theorem tight_modFactor_iff (hη1 : η ≤ 1) {i : V} :
    Tight G (modFactor G β η A) η A i ↔ Tight G β η A i := by
  unfold Tight; rw [tinyDeg_modFactor hη1]

theorem loose_modFactor_iff (hη1 : η ≤ 1) {i : V} :
    Loose G (modFactor G β η A) η A i ↔ Loose G β η A i := by
  unfold Loose; rw [tinyDeg_modFactor hη1]

/-- With the modified factors every non-tiny edge at a tight site is neutral. -/
theorem modFactor_neutral (hη1 : η ≤ 1) {i j : V} (hij : G.Adj i j)
    (hi : Tight G (modFactor G β η A) η A i) (hηij : η ≤ modFactor G β η A s(i, j)) :
    modFactor G β η A s(i, j) = 1 := by
  rw [tight_modFactor_iff hη1] at hi
  unfold modFactor at hηij ⊢
  split_ifs with hR
  · rfl
  · rw [if_neg hR] at hηij
    exact absurd (mem_removedEdges_mk.2 ⟨hij, hηij, Or.inl hi⟩) hR

/-- The modified weight is the weight of the retained graph. -/
theorem pw_modFactor_eq_retained (x : V → ℕ) :
    pw G (modFactor G β η A) A x = pw (retainedGraph G β η A) β A x := by
  unfold pw
  rw [prod_mono_modFactor]
  congr 2
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_filter, mem_mono_mk, retainedGraph_adj]
    tauto

/-! #### Components -/

theorem tinyGraph_adj_of_retained {i j : V} (h : AllTight G β η A i)
    (hij : (retainedGraph G β η A).Adj i j) : (tinyGraph G β η).Adj i j := by
  have hTi : Tight G β η A i := h i (SimpleGraph.Reachable.refl i)
  refine ⟨hij.1, ?_⟩
  by_contra hlt
  exact hij.2 (mem_removedEdges_mk.2 ⟨hij.1, not_lt.1 hlt, Or.inl hTi⟩)

/-- No retained edge leaves an all-tight tiny component. -/
theorem allTight_of_retained {i j : V} (h : AllTight G β η A i)
    (hij : (retainedGraph G β η A).Adj i j) :
    AllTight G β η A j ∧ (tinyGraph G β η).Reachable i j := by
  have hF := tinyGraph_adj_of_retained h hij
  exact ⟨fun k hk => h k (hF.reachable.trans hk), hF.reachable⟩

/-- On an all-tight tiny component every retained factor is below `η`. -/
theorem retained_factor_lt {i j : V} (h : AllTight G β η A i)
    (hij : (retainedGraph G β η A).Adj i j) : β s(i, j) < η :=
  (tinyGraph_adj_of_retained h hij).2

/-- On an all-tight tiny component the list size is the retained degree. -/
theorem card_eq_retained_degree {i : V} (h : AllTight G β η A i) :
    (A i).card = (retainedGraph G β η A).degree i := by
  have hTi : Tight G β η A i := h i (SimpleGraph.Reachable.refl i)
  rw [hTi, tinyDeg, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset]
  constructor
  · intro hw
    refine ⟨hw.1, fun hR => ?_⟩
    have := (mem_removedEdges_mk.1 hR).2.1
    linarith [hw.2]
  · intro hw
    exact tinyGraph_adj_of_retained h hw

/-- Every other tiny component contains a loose site. -/
theorem exists_loose_of_not_allTight (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    {i : V} (h : ¬ AllTight G β η A i) :
    ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j := by
  unfold AllTight at h
  push Not at h
  obtain ⟨j, hj, hnt⟩ := h
  refine ⟨j, hj, ?_⟩
  rcases tight_or_loose hβ1 (hspare j) hη (degree_add_two_le hηΔ hη.le j) with h' | h'
  · exact absurd h' hnt
  · exact h'

/-- A retained non-tiny edge has two loose ends (and factor at least `η`). -/
theorem loose_of_retained_nontiny (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    {i j : V} (hij : (retainedGraph G β η A).Adj i j) (hηij : η ≤ β s(i, j)) :
    Loose G β η A i ∧ Loose G β η A j := by
  constructor
  · rcases tight_or_loose hβ1 (hspare i) hη (degree_add_two_le hηΔ hη.le i) with h' | h'
    · exact absurd (mem_removedEdges_mk.2 ⟨hij.1, hηij, Or.inl h'⟩) hij.2
    · exact h'
  · rcases tight_or_loose hβ1 (hspare j) hη (degree_add_two_le hηΔ hη.le j) with h' | h'
    · exact absurd (mem_removedEdges_mk.2 ⟨hij.1, hηij, Or.inr h'⟩) hij.2
    · exact h'

end Decomposition

end

end Potts.Counting
