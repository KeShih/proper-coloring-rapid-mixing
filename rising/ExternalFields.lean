import Bit.Corollary

/-!
# List Potts counting in external fields

A fixed leaf for each listed entry realizes the activity of that entry.
The construction never iterates up to the largest color name. All identities
hold on the boundary, including zero activities, hard edges and empty lists.
-/

open Finset Potts Potts.Final Thermal.Exceptions Bit Bit.Work

noncomputable section
namespace Rising.Fields

variable {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ)
  (β : Sym2 V → ℚ) (h : V → ℕ → ℚ)

abbrev Entry (L : V → Finset ℕ) := Σ i, ↥(L i)
abbrev Site (L : V → Finset ℕ) := V ⊕ Entry L

def adj : Site L → Site L → Prop
  | .inl i, .inl j => G.Adj i j
  | .inl i, .inr z => i = z.1
  | .inr z, .inl i => i = z.1
  | .inr _, .inr _ => False

def graph : SimpleGraph (Site L) where
  Adj := adj G L
  symm := ⟨by
    intro i j hij
    cases i <;> cases j
    · exact SimpleGraph.Adj.symm (G := G) hij
    all_goals exact hij⟩
  loopless := ⟨by
    intro i hi
    cases i
    · exact G.irrefl hi
    · exact hi⟩

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (graph G L).Adj := by
  intro i j
  change Decidable (adj G L i j)
  cases i <;> cases j <;> simp only [adj] <;> infer_instance

def lists : Site L → Finset ℕ
  | .inl i => L i
  | .inr z => {z.2.val}

def pair : Site L → Site L → ℚ
  | .inl i, .inl j => β s(i,j)
  | .inl _, .inr z => h z.1 z.2.val
  | .inr z, .inl _ => h z.1 z.2.val
  | .inr _, .inr _ => 1

def factor : Sym2 (Site L) → ℚ :=
  Sym2.lift ⟨pair L β h, by
    intro i j
    cases i <;> cases j <;> first | rfl | simp only [pair, Sym2.eq_swap]⟩

def old (e : Sym2 V) : Sym2 (Site L) := Sym2.map Sum.inl e
def newEdge (z : Entry L) : Sym2 (Site L) := s(.inl z.1, .inr z)

@[simp] lemma old_factor (e : Sym2 V) : factor L β h (old L e) = β e := by
  induction e using Sym2.ind with | h i j => rfl

@[simp] lemma new_factor (z : Entry L) : factor L β h (newEdge L z) = h z.1 z.2.val := rfl

def extend (x : V → ℕ) : Site L → ℕ
  | .inl i => x i
  | .inr z => z.2.val

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma entries {M : Type} [AddCommMonoid M] (f : V → ℕ → M) :
    ∑ z : Entry L, f z.1 z.2.val = ∑ i, ∑ a ∈ L i, f i a := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (sum_attach (L i) (f i)).trans rfl

omit [DecidableEq V] in
lemma entry_card : Fintype.card (Entry L) = ∑ i, (L i).card := by
  simp [Entry, Fintype.card_sigma]

/-- Splitting all edges into old edges and one edge for each input entry. -/
@[to_additive]
lemma prod_edges {M : Type} [CommMonoid M] (f : Sym2 (Site L) → M) :
    ∏ e ∈ (graph G L).edgeFinset, f e =
    (∏ e ∈ G.edgeFinset, f (old L e)) * ∏ z : Entry L, f (newEdge L z) := by
  let F := Sum.elim (old L) (newEdge L)
  have aux : ∏ k ∈ G.edgeFinset.disjSum (univ : Finset (Entry L)), f (F k) =
       (∏ e ∈ G.edgeFinset, f (old L e)) * ∏ z : Entry L, f (newEdge L z) := by
    rw [prod_disjSum]
    rfl
  rw [← aux]
  symm
  refine prod_bij (fun k _ => F k) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro (e|z) he
    · induction e using Sym2.ind with
      | h i j =>
        change s(Sum.inl i, Sum.inl j) ∈ (graph G L).edgeFinset
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        change G.Adj i j
        simpa only [inl_mem_disjSum, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          using he
    · change s(.inl z.1, .inr z) ∈ (graph G L).edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (rfl : z.1 = z.1)
  · rintro (e|z) _ (e'|z') _ heq
    · induction e using Sym2.ind with
      | h i j =>
        induction e' using Sym2.ind with
        | h k l =>
          change old L s(i,j) = old L s(k,l) at heq
          simpa [old, Sym2.eq_iff] using heq
    · induction e using Sym2.ind with
      | h i j =>
        change old L s(i,j) = newEdge L z' at heq
        simp [old, newEdge] at heq
    · induction e' using Sym2.ind with
      | h i j =>
        change newEdge L z = old L s(i,j) at heq
        simp [old, newEdge] at heq
    · change newEdge L z = newEdge L z' at heq
      exact congrArg Sum.inr (Sum.inr.inj ((Sym2.eq_iff.mp heq).resolve_right (by simp)).2)
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      change adj G L u v at he
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          exact ⟨.inl s(i,j), inl_mem_disjSum.mpr
            (by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact he), rfl⟩
        | inr z =>
          change i = z.1 at he
          subst i
          exact ⟨.inr z, inr_mem_disjSum.mpr (mem_univ z), rfl⟩
      | inr z =>
        cases v with
        | inl i =>
          change i = z.1 at he
          subst i
          exact ⟨.inr z, inr_mem_disjSum.mpr (mem_univ z), Sym2.eq_swap⟩
        | inr t => exact False.elim he

/-- The target on the original graph. -/
def partition : ℝ := ∑ x ∈ Fintype.piFinset L,
    (∏ e ∈ mono G x, (β e : ℝ)) * ∏ i, (h i (x i) : ℝ)

lemma contribution {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    (∏ e ∈ mono (graph G L) (extend L x), (factor L β h e : ℝ)) =
      (∏ e ∈ mono G x, (β e : ℝ)) * ∏ i, (h i (x i) : ℝ) := by
  unfold mono
  rw [prod_filter, prod_edges, prod_filter]
  congr 1
  · refine prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | h i j => rfl
  · rw [Fintype.prod_sigma]
    refine prod_congr rfl fun i _ => ?_
    let a : ↥(L i) := ⟨x i, Fintype.mem_piFinset.mp hx i⟩
    rw [prod_eq_single a]
    · simp [extend, newEdge, a, factor, pair]
    · intro b _ hne
      have hn : x i ≠ b.val := fun he => hne (Subtype.ext he.symm)
      simp [extend, newEdge, hn]
    · simp

theorem partition_eq : trueZ (graph G L) (factor L β h) (lists L) = partition G L β h := by
  unfold trueZ partition
  symm
  refine sum_bij (fun x _ => extend L x) ?_ ?_ ?_ (fun x hx => (contribution G L β h hx).symm)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    rintro (i|z)
    · exact Fintype.mem_piFinset.mp hx i
    · exact mem_singleton_self _
  · intro x _ y _ hxy
    exact funext fun i => congrFun hxy (.inl i)
  · intro x hx
    have hi := Fintype.mem_piFinset.mp hx
    refine ⟨fun i => x (.inl i), Fintype.mem_piFinset.mpr (fun i => hi (.inl i)), ?_⟩
    funext i
    cases i with
    | inl => rfl
    | inr z => exact (mem_singleton.mp (hi (.inr z))).symm


lemma factor_bounds (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 ≤ h i a ∧ h i a ≤ 1) :
    ∀ e ∈ (graph G L).edgeFinset, 0 ≤ factor L β h e ∧ factor L β h e ≤ 1 := by
  intro e he
  induction e using Sym2.ind with
  | h i j =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hb s(i,j) (by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact he)
      | inr z => exact hh z.1 z.2.val z.2.property
    | inr z =>
      cases j with
      | inl _ => exact hh z.1 z.2.val z.2.property
      | inr _ => exact False.elim he

/-- The loss in effective spare is exactly the activity deficit. -/
lemma incident (i : V) :
    ∑ e ∈ (graph G L).incidenceFinset (.inl i), (1 - factor L β h e) =
      (∑ e ∈ G.incidenceFinset i, (1 - β e)) +
      ((L i).card - ∑ a ∈ L i, h i a : ℚ) := by
  let S : Finset (Entry L) := univ.filter (fun z => i = z.1)
  have hn : (graph G L).neighborFinset (.inl i) = (G.neighborFinset i).disjSum S := by
    ext z
    cases z with
    | inl j =>
      rw [SimpleGraph.mem_neighborFinset, inl_mem_disjSum, SimpleGraph.mem_neighborFinset]
      exact Iff.rfl
    | inr z =>
      rw [SimpleGraph.mem_neighborFinset, inr_mem_disjSum]
      change (i = z.1) ↔ _
      simp [S]
  rw [Counting.sum_incidenceFinset, Counting.sum_incidenceFinset, hn, sum_disjSum]
  apply congrArg (fun y : ℚ => (∑ j ∈ G.neighborFinset i, (1 - β s(i,j))) + y)
  have he : (∑ a ∈ L i, (1 - h i a)) = ((L i).card - ∑ a ∈ L i, h i a : ℚ) := by
    simp [sum_sub_distrib]
  rw [← he]
  symm
  refine sum_bij (fun a ha => (⟨i,⟨a,ha⟩⟩ : Entry L)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro a ha b hb e
    exact congrArg (fun z : Entry L => z.2.val) e
  · rintro ⟨j,b⟩ hmem
    have hj : i = j := (mem_filter.mp hmem).2
    subst j
    exact ⟨b.val,b.property,rfl⟩

lemma leaf_incident (z : Entry L) :
    ∑ e ∈ (graph G L).incidenceFinset (.inr z), (1 - factor L β h e) =
      1 - h z.1 z.2.val := by
  have hn : (graph G L).neighborFinset (.inr z) = {.inl z.1} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset,mem_singleton]
    change adj G L (.inr z) v ↔ _
    cases v <;> simp [adj]
  rw [Counting.sum_incidenceFinset, hn, sum_singleton]
  rfl

def deficient : Finset V :=
  univ.filter fun i => ∑ a ∈ L i, h i a < ∑ e ∈ G.incidenceFinset i, (1 - β e)

theorem exceptional_product (hh : ∀ i, ∀ a ∈ L i, 0 ≤ h i a ∧ h i a ≤ 1) :
    ∏ z ∈ exceptional (graph G L) (lists L) (factor L β h), (lists L z).card =
    ∏ i ∈ deficient G L β h, (L i).card := by
  have he : exceptional (graph G L) (lists L) (factor L β h) =
      (deficient G L β h).disjSum (∅ : Finset (Entry L)) := by
    ext z
    cases z with
    | inl i =>
      rw [exceptional, mem_filter, inl_mem_disjSum, deficient, mem_filter, incident]
      simp only [mem_univ, true_and, lists]
      constructor <;> intro hlt <;> linarith
    | inr z =>
      have hn := (hh z.1 z.2.val z.2.property).1
      rw [exceptional, mem_filter, inr_mem_disjSum, leaf_incident]
      simp only [mem_univ, true_and, lists, card_singleton, Nat.cast_one, notMem_empty, iff_false]
      linarith
  rw [he, prod_disjSum, prod_empty, mul_one]
  rfl

/-- Input size includes the actual widths of the rational activities. -/
def mass (ε δ : ℚ) : ℕ :=
  listMass G L β ε δ + ∑ i, ∑ a ∈ L i, height (h i a)

theorem linear_size (ε δ : ℚ) :
    listMass (graph G L) (lists L) (factor L β h) ε δ ≤ 4 * mass G L β h ε δ := by
  have ec : (graph G L).edgeFinset.card = G.edgeFinset.card + Fintype.card (Entry L) := by
    simpa using sum_edges G L (fun _ => (1:ℕ))
  have lc : (∑ z : Site L, (lists L z).card) =
      (∑ i, (L i).card) + Fintype.card (Entry L) := by
    rw [Fintype.sum_sum_type]
    simp [lists]
  have names : publicWidth (lists L) = publicWidth L + publicWidth L := by
    unfold publicWidth
    rw [Fintype.sum_sum_type]
    simp only [lists, sum_singleton]
    exact congrArg ((∑ i, ∑ a ∈ L i, Nat.clog 2 a) + ·) (entries L (fun _ a => Nat.clog 2 a))
  have widths : dataWidth (graph G L) (factor L β h) ε δ =
      dataWidth G β ε δ + ∑ i, ∑ a ∈ L i, height (h i a) := by
    unfold dataWidth
    rw [sum_edges]
    simp only [old_factor, new_factor]
    rw [entries L (fun i a => height (h i a))]
    omega
  unfold mass listMass listSize
  rw [ec, lc, names, widths]
  change Fintype.card (V ⊕ Entry L) + _ + _ + _ + _ + _ + _ + _ ≤ _
  rw [Fintype.card_sum, entry_card]
  omega


/-- Pay a quadratic setup charge for copying the explicit graph and the
leaf records. All sampling and estimation costs are those of the certified
list algorithm in the same register model. -/
def setup (m : ℕ) : ℕ := 16*(m+1)^2

def prepare (m : ℕ) (P : Machine) : Machine :=
  ⟨P.bits, fun w => (P.run w).pad (setup m)⟩

def machine (ε δ : ℚ) : Machine :=
  prepare (mass G L β h ε δ)
    (exceptMachine (graph G L) (lists L) (factor L β h) ε δ)

def budget (m b : ℕ) : ℕ := allowance m b (b+setup m) b

lemma prepare_scheme {P : Machine} {z : ℝ} {ε δ : ℚ} {m b : ℕ}
    (hp : Scheme P z ε δ m b) : Scheme (prepare m P) z ε δ m (budget m b) := by
  refine scheme_of hp.1 hp.2.1 (fun w => (hp.2.2 w).2) ?_
  intro w
  have ht := (hp.2.2 w).1
  have h1 : 1 ≤ fee (m + P.bits + (P.run w).ticks + 2) := by
    unfold fee
    exact Nat.succ_le_of_lt (by positivity)
  have h2 := Nat.mul_le_mul_left ((P.run w).ticks + 1) h1
  rw [Nat.mul_one] at h2
  have hx : (P.run w).ticks + 1 ≤ b := h2.trans ht
  exact Nat.add_le_add (by omega : (P.run w).ticks ≤ b) le_rfl

open Bit.Work.Growth

/-- A fixed polynomial bound on the number of assignments to vertices
below the activity threshold suffices. It may be zero. All bounds are in
the original input size, including public color names and external fields. -/
theorem polynomial_exceptions {f : ℕ → ℕ} (hf : Bit.Work.Poly f) :
    ∃ a d : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (A : W → Finset ℕ)
      (b : Sym2 W → ℚ) (g : W → ℕ → ℚ) (ε δ : ℚ),
      (∀ e ∈ H.edgeFinset, 0 ≤ b e ∧ b e ≤ 1) →
      (∀ i, ∀ c ∈ A i, 0 ≤ g i c ∧ g i c ≤ 1) →
      0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let m := mass H A b g ε δ
      (∏ i ∈ deficient H A b g, (A i).card) ≤ f m →
      Certified (machine H A b g ε δ) (partition H A b g) ε δ m (a*(m+1)^d) := by
  have p := branch_poly Bit.Work.Poly.var (((Bit.Work.Poly.const 4).mul Bit.Work.Poly.var).add hf)
  have ps : Bit.Work.Poly setup := (Bit.Work.Poly.const 16).mul ((Bit.Work.Poly.var.add (Bit.Work.Poly.const 1)).pow 2)
  obtain ⟨a,d,hp⟩ := p_allowance Bit.Work.Poly.var p (p.add ps) p
  refine ⟨a,d,?_⟩
  intro W _ _ H _ A b g e t hb hg he he1 ht ht1 m hr
  have hm : listMass (graph H A) (lists A) (factor A b g) e t ≤ 4*m + f m :=
    (linear_size H A b g e t).trans (Nat.le_add_right ..)
  have hR : (∏ z ∈ exceptional (graph H A) (lists A) (factor A b g), (lists A z).card)
      ≤ 4*m + f m := by
    rw [exceptional_product H A b g hg]
    exact hr.trans (Nat.le_add_left ..)
  have hs := exceptional_scheme (m := m) (factor_bounds H A b g hb hg) he he1 ht ht1 hm hR
  rw [partition_eq] at hs
  exact (scheme_mono (prepare_scheme hs) (hp m)).certified

/-- Corollary 1.2. The effective-degree test includes equality. The zero
decision is exact and every supported instance has a positive answer on
every tape, even when some activities or edge factors vanish. -/
theorem field_fpras :
    ∃ a d : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (A : W → Finset ℕ)
      (b : Sym2 W → ℚ) (g : W → ℕ → ℚ) (ε δ : ℚ),
      (∀ e ∈ H.edgeFinset, 0 ≤ b e ∧ b e ≤ 1) →
      (∀ i, ∀ c ∈ A i, 0 ≤ g i c ∧ g i c ≤ 1) →
      (∀ i, ∑ e ∈ H.incidenceFinset i, (1-b e) ≤ ∑ c ∈ A i, g i c) →
      0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let m := mass H A b g ε δ
      Certified (machine H A b g ε δ) (partition H A b g) ε δ m (a*(m+1)^d) := by
  obtain ⟨a,d,hp⟩ := polynomial_exceptions (Bit.Work.Poly.const 1)
  refine ⟨a,d,?_⟩
  intro W _ _ H _ A b g e t hb hg hs he he1 ht ht1
  apply hp H A b g e t hb hg he he1 ht ht1
  have h0 : deficient H A b g = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (not_lt_of_ge (hs i)) (mem_filter.mp hi).2
  simp [h0]

end Rising.Fields
end
#print axioms Rising.Fields.partition_eq
#print axioms Rising.Fields.linear_size
#print axioms Rising.Fields.exceptional_product
#print axioms Rising.Fields.polynomial_exceptions
#print axioms Rising.Fields.field_fpras
