import Optimal.Field.LeafDefs

/-! # The spin marginal on the graph with fixed leaves

Projection onto the original sites is a bijection from the support to proper
colorings. Each original site has exactly one monochromatic leaf edge, which
contributes the activity of the color chosen there.
-/

open Finset ColoringFiveQuarters Potts Potts.Sampling

noncomputable section
namespace Optimal.Field

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {h : V → ℕ → ℝ} {q : ℕ}

private def extendLeaf (q : ℕ) (x : V → ℕ) : LV V q → ℕ
  | .inl i => x i
  | .inr z => z.2.val

omit [DecidableEq V] in
private lemma mono_iff {u v : V} {x : V → ℕ} :
    s(u,v) ∈ mono G x ↔ G.Adj u v ∧ x u = x v := by
  simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq]

/-- The map from a site to its unique monochromatic edge is a bijection. -/
private lemma leaf_prod (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Ω G A) :
    (∏ e ∈ mono (leafGraph G A q) (extendLeaf q x), leafBeta h q e) = wt univ h x := by
  obtain ⟨hl, hc⟩ := (mem_Ω_iff _ _ _).mp hx
  let color (i : V) : Fin q := ⟨x i, mem_range.mp (hA i (hl i))⟩
  let edge (i : V) : Sym2 (LV V q) := s(.inl i, .inr (i, color i))
  symm
  unfold wt
  refine prod_bij (fun i _ => edge i) ?_ ?_ ?_ ?_
  · intro i _
    exact mono_iff.mpr ⟨⟨rfl, hl i⟩, rfl⟩
  · intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨hij, _⟩ | ⟨hij, _⟩
    · exact Sum.inl.inj hij
    · cases hij
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hadj, hcol⟩ := mono_iff.mp he
      cases u with
      | inl i =>
        cases v with
        | inl j => exact (hc i j hadj hcol).elim
        | inr z =>
          have hz : (i, color i) = z := Prod.ext hadj.1 (Fin.ext hcol)
          refine ⟨i, mem_univ i, ?_⟩
          unfold edge
          rw [hz]
      | inr z =>
        cases v with
        | inl i =>
          have hz : (i, color i) = z := Prod.ext hadj.1 (Fin.ext hcol.symm)
          refine ⟨i, mem_univ i, ?_⟩
          unfold edge
          rw [hz, Sym2.eq_swap]
        | inr z' => exact False.elim hadj
  · intro i _
    rfl

private lemma leaf_closed_form (hA : ∀ i, A i ⊆ range q)
    {x : LV V q → ℕ} (hx : x ∈ states (leafList A q) q) :
    weight (leafGraph G A q) (leafBeta h q) 0 (leafList A q) q x =
      (∏ i ∈ blanks q x, (0 : LV V q → ℝ) i) *
        ∏ e ∈ mono (leafGraph G A q) x, leafBeta h q e := by
  have hl : ∀ i, leafList A q i ⊆ range q := by
    rintro (i | z)
    · exact hA i
    · exact singleton_subset_iff.mpr (mem_range.mpr z.2.isLt)
  rw [weight_eq_potts _ _ _ _ _ hl, FlagAvg.potts_of_mem _ _ _ _ _ hx]

private lemma leaf_state_weight (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Ω G A) :
    extendLeaf q x ∈ states (leafList A q) q ∧
    weight (leafGraph G A q) (leafBeta h q) 0 (leafList A q) q (extendLeaf q x) =
      wt univ h x := by
  have hl := ((mem_Ω_iff _ _ _).mp hx).1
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
    {x : LV V q → ℕ} (hx : x ∈ supp (leafGraph G A q) (leafBeta h q) 0 (leafList A q) q) :
    (fun i => x (.inl i)) ∈ Ω G A ∧ extendLeaf q (fun i => x (.inl i)) = x := by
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
  · refine (mem_Ω_iff _ _ _).mpr ⟨fun i => hl (.inl i), ?_⟩
    intro i j hij heq
    have he : s(.inl i, .inl j) ∈ mono (leafGraph G A q) x :=
      mono_iff.mpr ⟨hij, heq⟩
    rw [prod_eq_zero he (leafBeta_ll h q i j), mul_zero] at hw
    exact lt_irrefl _ hw
  · funext v
    cases v with
    | inl i => rfl
    | inr z => exact (mem_singleton.mp (hl (.inr z))).symm

/-- Summing an observable of the original sites against the spin marginal is
equivalent to summing it over proper list colorings with external fields. -/
theorem sum_support (hA : ∀ i, A i ⊆ range q)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ supp (leafGraph G A q) (leafBeta h q) 0 (leafList A q) q,
        weight (leafGraph G A q) (leafBeta h q) 0 (leafList A q) q x * f (fun i => x (.inl i))) =
      ∑ x ∈ Ω G A, wt univ h x * f x := by
  symm
  refine sum_bij (fun x _ => extendLeaf q x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs, hw⟩ := leaf_state_weight (h := h) hA hx
    refine mem_filter.mpr ⟨hs, ?_⟩
    rw [hw]
    exact prod_pos fun i _ => (hh i _ (((mem_Ω_iff _ _ _).mp hx).1 i)).1
  · intro x _ y _ heq
    exact funext fun i => congrFun heq (.inl i)
  · intro x hx
    obtain ⟨hproj, heq⟩ := leaf_projection hA hx
    exact ⟨_, hproj, heq⟩
  · intro x hx
    rw [(leaf_state_weight (h := h) hA hx).2]
    rfl

end Optimal.Field
