import FieldVariance
import ExternalFields

/-!
# Real external fields in the single-site variance bound

Each nonzero list entry is represented by a leaf pinned at that color.
Give it a second, unused color in the nominal lists, so no newly added
edge is free. Restrict the resulting inequality to the original sites.
-/

open Finset ColoringFiveQuarters Potts Potts.Loc

noncomputable section
namespace Rising.Fields.Warm

variable {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ)
  (β : Sym2 V → ℝ) (h : V → ℕ → ℝ)

def pair : Site L → Site L → ℝ
  | .inl i, .inl j => β s(i,j)
  | .inl _, .inr z => h z.1 z.2.val
  | .inr z, .inl _ => h z.1 z.2.val
  | .inr _, .inr _ => 1

def factor : Sym2 (Site L) → ℝ :=
  Sym2.lift ⟨pair L β h, by
    intro i j
    cases i <;> cases j <;> first | rfl | simp only [pair, Sym2.eq_swap]⟩

@[simp] lemma old_factor (e : Sym2 V) : factor L β h (old L e) = β e := by
  induction e using Sym2.ind with | h i j => rfl

@[simp] lemma new_factor (z : Entry L) : factor L β h (newEdge L z) = h z.1 z.2.val := rfl

def nominal (q : ℕ) : Site L → Finset ℕ
  | .inl i => L i
  | .inr z => {z.2.val, q}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def weight (x : V → ℕ) : ℝ :=
  (∏ e ∈ mono G x, β e) * ∏ i, h i (x i)

lemma contribution {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    (∏ e ∈ mono (graph G L) (extend L x), factor L β h e) =
      (∏ e ∈ mono G x, β e) * ∏ i, h i (x i) := by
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

lemma factor_bounds (hb : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1) :
    ∀ e ∈ (graph G L).edgeFinset, 0 < factor L β h e ∧ factor L β h e ≤ 1 := by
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
      ((L i).card - ∑ a ∈ L i, h i a : ℝ) := by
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
  apply congrArg (fun y : ℝ => (∑ j ∈ G.neighborFinset i, (1 - β s(i,j))) + y)
  have he : (∑ a ∈ L i, (1 - h i a)) = ((L i).card - ∑ a ∈ L i, h i a : ℝ) := by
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

lemma extend_mem {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    extend L x ∈ Fintype.piFinset (lists L) := by
  apply Fintype.mem_piFinset.mpr
  rintro (i|z)
  · exact Fintype.mem_piFinset.mp hx i
  · exact mem_singleton_self _

lemma sum_ext (g : (Site L → ℕ) → ℝ) :
    ∑ y ∈ Fintype.piFinset (lists L), pw (graph G L) (factor L β h) (lists L) y * g y =
      ∑ x ∈ Fintype.piFinset L, weight G β h x * g (extend L x) := by
  symm
  refine sum_bij (fun x _ => extend L x) (fun x hx => extend_mem L hx) ?_ ?_ ?_
  · intro x _ y _ hxy
    exact funext fun i => congrFun hxy (.inl i)
  · intro x hx
    have hi := Fintype.mem_piFinset.mp hx
    refine ⟨fun i => x (.inl i), Fintype.mem_piFinset.mpr (fun i => hi (.inl i)), ?_⟩
    funext i
    cases i with
    | inl => rfl
    | inr z => exact (mem_singleton.mp (hi (.inr z))).symm
  · intro x hx
    rw [pw, if_pos (extend_mem L hx), one_mul, contribution G L β h hx]
    rfl

private lemma common_floor {α : Type*} (s : Finset α) (g : α → ℝ)
    (hpos : ∀ a ∈ s, 0 < g a) : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hg⟩ := ih fun i hi => hpos i (mem_insert_of_mem hi)
    refine ⟨min (g a) c, lt_min (hpos a (mem_insert_self _ _)) hc, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hg y hs)

lemma free_bounds {q : ℕ} (hL : ∀ v, L v ⊆ range q)
    {b : ℝ} (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ freeEdges (graph G L) (nominal L q) (lists L),
      b ≤ factor L β h e ∧ factor L β h e ≤ 1 := by
  have hn : ∀ z : Entry L, lists L (.inr z) ≠ nominal L q (.inr z) := by
    intro z he
    have hq' : q ∈ lists L (.inr z) := by rw [he]; simp [nominal]
    exact (mem_range.mp (hL _ z.2.property)).ne (mem_singleton.mp hq').symm
  intro e he
  induction e using Sym2.ind with
  | h i j =>
    obtain ⟨heg, hall⟩ := mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heg
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hB s(i,j) (by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact heg)
      | inr z => exact False.elim (hn z (hall (.inr z) (by simp [mem_ends])))
    | inr z => exact False.elim (hn z (hall (.inr z) (by simp [mem_ends])))

lemma lift_variance {q : ℕ} (hL : ∀ v, L v ⊆ range q)
    (hne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ∑ a ∈ L i, h i a)
    (g : (Site L → ℕ) → ℝ) :
    cvar (Fintype.piFinset (lists L)) (pw (graph G L) (factor L β h) (lists L)) g ∅ ≤
      (critD (q+1) b (G.edgeFinset.card + ∑ i, (L i).card) * Real.exp 1) *
      ∑ i, cvar (Fintype.piFinset (lists L)) (pw (graph G L) (factor L β h) (lists L))
        g (univ.erase i) := by
  have hpos := factor_bounds G L β h (fun e he => ⟨hb.trans_le (hB e he).1, (hB e he).2⟩) hh
  obtain ⟨c,hc,hc'⟩ := common_floor (graph G L).edgeFinset (factor L β h) fun e he => (hpos e he).1
  have hcard : (graph G L).edgeFinset.card = G.edgeFinset.card + ∑ i, (L i).card := by
    simpa [entry_card] using sum_edges G L (fun _ => (1:ℕ))
  rw [← hcard]
  refine pinned_site_variance (graph G L) (L := nominal L q) (Nat.succ_pos q) ?_ ?_ ?_
    hb hb1 hc (fun e he => ⟨hc' e he,(hpos e he).2⟩) (free_bounds G L β h hL hB) ?_ g
  · rintro (i|z)
    · exact (hL i).trans (range_mono (Nat.le_succ q))
    · intro a ha
      rcases mem_insert.mp ha with rfl|hq
      · exact (range_mono (Nat.le_succ q)) (hL z.1 z.2.property)
      · rw [mem_singleton.mp hq]; simp
  · rintro (i|z)
    · exact hne i
    · exact ⟨_, mem_insert_self _ _⟩
  · rintro (i|z)
    · exact Or.inl rfl
    · exact Or.inr ⟨z.2.val, mem_insert_self _ _, rfl⟩
  · rintro (i|z)
    · rw [incident]
      change _ ≤ ((L i).card : ℝ)
      linarith [hs i]
    · rw [leaf_incident]
      have hn : (nominal L q (.inr z)).Nonempty := ⟨_, mem_insert_self _ _⟩
      have hc1 : (1 : ℝ) ≤ (nominal L q (.inr z)).card := by
        exact_mod_cast show 1 ≤ (nominal L q (.inr z)).card from card_pos.mpr hn
      linarith [(hh _ _ z.2.property).1]

/-- Forget the fixed leaves. -/
def readBack (y : Site L → ℕ) (i : V) : ℕ := y (.inl i)

theorem field_variance {q : ℕ} (hL : ∀ v, L v ⊆ range q)
    (hne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ∑ a ∈ L i, h i a)
    (f : (V → ℕ) → ℝ) :
    cvar (Fintype.piFinset L) (weight G β h) f ∅ ≤
      (critD (q+1) b (G.edgeFinset.card + ∑ i, (L i).card) * Real.exp 1) *
      ∑ i, cvar (Fintype.piFinset L) (weight G β h) f (univ.erase i) := by
  let Ω := Fintype.piFinset L
  let Λ := Fintype.piFinset (lists L)
  let w := weight G β h
  let ρ := pw (graph G L) (factor L β h) (lists L)
  let g := f ∘ readBack L
  have hw : ∀ x ∈ Ω, 0 ≤ w x := by
    intro x hx
    exact mul_nonneg (prod_nonneg fun e he =>
      hb.le.trans (hB e (mem_filter.mp he).1).1) (prod_nonneg fun i _ =>
        (hh _ _ (Fintype.mem_piFinset.mp hx i)).1.le)
  have hpos := factor_bounds G L β h (fun e he => ⟨hb.trans_le (hB e he).1, (hB e he).2⟩) hh
  have hρ : ∀ y ∈ Λ, 0 ≤ ρ y := fun y _ =>
    pw_nonneg (graph G L) (fun e he => (hpos e he).1.le) _ y
  have left : cvar Ω w f ∅ ≤ cvar Λ ρ g ∅ := by
    let d := condE Λ ρ g ∅
    have hd : UConst Ω ∅ (d ∘ extend L) := fun x hx y hy _ =>
      condE_congr Λ ρ g ∅ (by simp)
    refine (cvar_le_of_uconst f hw hd).trans ?_
    change _ ≤ ∑ y ∈ Λ, ρ y * (g y - d y) ^ 2
    exact (sum_ext G L β h (fun y => (g y - d y) ^ 2)).symm.le
  have site : ∀ i : V, cvar Λ ρ g (univ.erase (.inl i)) ≤ cvar Ω w f (univ.erase i) := by
    intro i
    let d := condE Ω w f (univ.erase i)
    have hd : UConst Λ (univ.erase (.inl i)) (d ∘ readBack L) := by
      intro x _ y _ hxy
      refine condE_congr Ω w f (univ.erase i) ?_
      intro j hj
      exact hxy (.inl j) (by simp [(mem_erase.mp hj).1])
    refine (cvar_le_of_uconst g hρ hd).trans ?_
    exact (sum_ext G L β h (fun y => (g y - d (readBack L y)) ^ 2)).le
  have leaf : ∀ z : Entry L, cvar Λ ρ g (univ.erase (.inr z)) ≤ 0 := by
    intro z
    have hg : UConst Λ (univ.erase (.inr z)) g := by
      intro x _ y _ hxy
      exact congrArg f (funext fun i => hxy (.inl i) (by simp))
    exact (cvar_le_of_uconst g hρ hg).trans (by simp)
  refine left.trans ((lift_variance G L β h hL hne hb hb1 hB hh hs g).trans ?_)
  have hd := one_le_critD (Nat.succ_pos q) hb (G.edgeFinset.card + ∑ i, (L i).card)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zero_le_one.trans hd) (Real.exp_pos _).le)
  rw [Fintype.sum_sum_type]
  exact (add_le_of_nonpos_right (sum_nonpos fun z _ => leaf z)).trans
    (sum_le_sum fun i _ => site i)

#print axioms Rising.Fields.Warm.field_variance
end Rising.Fields.Warm
end

