import Thermal.Leaf

/-! # The spin marginal on the graph with fixed leaves

Projection onto the original sites is a bijection from the support to list
assignments. Each original site has exactly one monochromatic leaf edge, which
contributes the activity of the color chosen there.
-/

open Finset ColoringFiveQuarters Potts Potts.Sampling
open Optimal (wt)
open Optimal.Field (LV leafGraph leafList)

noncomputable section
namespace Thermal.Field

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : ℝ} {A : V → Finset ℕ} {h : V → ℕ → ℝ} {q : ℕ}

private def extendLeaf (q : ℕ) (x : V → ℕ) : LV V q → ℕ
  | .inl i => x i
  | .inr z => z.2.val

omit [DecidableEq V] in
private lemma mono_iff {u v : V} {x : V → ℕ} :
    s(u,v) ∈ mono G x ↔ G.Adj u v ∧ x u = x v := by
  simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq]

/-- A monochromatic edge is either an original edge or the unique
matching pendant edge of an original vertex. -/
private lemma leaf_prod (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    (∏ e ∈ mono (leafGraph G A q) (extendLeaf q x), leafBeta B h q e) =
      B ^ (mono G x).card * wt univ h x := by
  have hl := Fintype.mem_piFinset.mp hx
  let color (i : V) : Fin q := ⟨x i, mem_range.mp (hA i (hl i))⟩
  let a : V → LV V q := Sum.inl
  let edge (i : V) : Sym2 (LV V q) := s(.inl i, .inr (i, color i))
  let orig (e : Sym2 V) := Sym2.map a e
  let F : Sym2 V ⊕ V → Sym2 (LV V q) := Sum.elim orig edge
  let src := (mono G x).disjSum (univ : Finset V)
  have hsource : (∏ k ∈ src, leafBeta B h q (F k)) = B ^ (mono G x).card * wt univ h x := by
    rw [prod_disjSum, ← prod_const]
    congr 1
    · refine prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h i j => rfl
  rw [← hsource]
  symm
  refine prod_bij (fun k _ => F k) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro (e|i) he
    · induction e using Sym2.ind with
      | h i j =>
        have hc := mono_iff.mp (inl_mem_disjSum.mp he)
        exact mono_iff.mpr ⟨hc.1,hc.2⟩
    · exact mono_iff.mpr ⟨⟨rfl,hl i⟩,rfl⟩
  · rintro (e|i) _ (f|j) _ hEq
    · induction e using Sym2.ind with
      | h u v =>
        induction f using Sym2.ind with
        | h y z =>
          change s(a u,a v) = s(a y,a z) at hEq
          simpa [Sym2.eq_iff, a] using hEq
    · induction e using Sym2.ind with
      | h u v =>
        change s(a u,a v) = edge j at hEq
        simp [a, edge] at hEq
    · induction f using Sym2.ind with
      | h u v =>
        change edge i = s(a u,a v) at hEq
        simp [a, edge] at hEq
    · change edge i = edge j at hEq
      exact congrArg Sum.inr (Sum.inl.inj ((Sym2.eq_iff.mp hEq).resolve_right (by simp)).1)
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hadj,hcol⟩ := mono_iff.mp he
      cases u with
      | inl i =>
        cases v with
        | inl j => exact ⟨.inl s(i,j), inl_mem_disjSum.mpr (mono_iff.mpr ⟨hadj,hcol⟩), rfl⟩
        | inr z =>
          have hz : (i,color i) = z := Prod.ext hadj.1 (Fin.ext hcol)
          exact ⟨.inr i, inr_mem_disjSum.mpr (mem_univ i), by rw [← hz]; rfl⟩
      | inr z =>
        cases v with
        | inl i =>
          have hz : (i,color i) = z := Prod.ext hadj.1 (Fin.ext hcol.symm)
          exact ⟨.inr i, inr_mem_disjSum.mpr (mem_univ i), by rw [← hz, Sym2.eq_swap]; rfl⟩
        | inr z' => exact False.elim hadj

private lemma leaf_closed_form (hA : ∀ i, A i ⊆ range q)
    {x : LV V q → ℕ} (hx : x ∈ states (leafList A q) q) :
    weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q x =
      (∏ i ∈ blanks q x, (0 : LV V q → ℝ) i) *
        ∏ e ∈ mono (leafGraph G A q) x, leafBeta B h q e := by
  have hl : ∀ i, leafList A q i ⊆ range q := by
    rintro (i | z)
    · exact hA i
    · exact singleton_subset_iff.mpr (mem_range.mpr z.2.isLt)
  rw [weight_eq_potts _ _ _ _ _ hl, FlagAvg.potts_of_mem _ _ _ _ _ hx]

private lemma leaf_state_weight (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    extendLeaf q x ∈ states (leafList A q) q ∧
    weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q (extendLeaf q x) =
      B ^ (mono G x).card * wt univ h x := by
  have hl := Fintype.mem_piFinset.mp hx
  have hs : extendLeaf q x ∈ states (leafList A q) q := by
    refine Fintype.mem_piFinset.mpr (fun v => mem_insert_of_mem ?_)
    cases v with
    | inl i => exact hl i
    | inr z => exact mem_singleton_self _
  have hb : blanks q (extendLeaf q x) = ∅ := by
    rw [blanks, filter_eq_empty_iff]
    intro i _
    have hlt : extendLeaf q x i < q := by
      cases i with
      | inl j => exact mem_range.mp (hA j (hl j))
      | inr z => exact z.2.isLt
    exact ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _))
  refine ⟨hs, ?_⟩
  rw [leaf_closed_form hA hs, hb, prod_empty, one_mul, leaf_prod hA hx]

private lemma leaf_projection (hA : ∀ i, A i ⊆ range q)
    {x : LV V q → ℕ} (hx : x ∈ supp (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q) :
    (fun i => x (.inl i)) ∈ Fintype.piFinset A ∧ extendLeaf q (fun i => x (.inl i)) = x := by
  obtain ⟨hs, hw⟩ := mem_filter.mp hx
  rw [leaf_closed_form hA hs] at hw
  have hl : ∀ i, x i ∈ leafList A q i := by
    intro i
    rcases mem_insert.mp (Fintype.mem_piFinset.mp hs i) with hbl | hmem
    · have hb : i ∈ blanks q x := mem_filter.mpr ⟨mem_univ _, hbl⟩
      have hz : (∏ v ∈ blanks q x, (0 : LV V q → ℝ) v) = 0 := prod_eq_zero hb rfl
      rw [hz, zero_mul] at hw
      exact (lt_irrefl _ hw).elim
    · exact hmem
  constructor
  · exact Fintype.mem_piFinset.mpr (fun i => hl (.inl i))
  · funext v
    cases v with
    | inl i => rfl
    | inr z => exact (mem_singleton.mp (hl (.inr z))).symm

/-- Summing an observable of the original sites against the spin marginal is
equivalent to summing it over list assignments with external fields. -/
theorem sum_support (hB : 0 < B) (hA : ∀ i, A i ⊆ range q)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ supp (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q,
        weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q x * f (fun i => x (.inl i))) =
      ∑ x ∈ Fintype.piFinset A, (B ^ (mono G x).card * wt univ h x) * f x := by
  symm
  refine sum_bij (fun x _ => extendLeaf q x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs, hw⟩ := leaf_state_weight (G := G) (h := h) (B := B) hA hx
    refine mem_filter.mpr ⟨hs, ?_⟩
    rw [hw]
    exact mul_pos (pow_pos hB _) (prod_pos fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1)
  · intro x _ y _ heq
    exact funext fun i => congrFun heq (.inl i)
  · intro x hx
    obtain ⟨hproj, heq⟩ := leaf_projection hA hx
    exact ⟨_, hproj, heq⟩
  · intro x hx
    rw [(leaf_state_weight (G := G) (B := B) (h := h) hA hx).2]
    rfl

end Thermal.Field
