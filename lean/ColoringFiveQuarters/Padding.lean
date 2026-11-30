import ColoringFiveQuarters.Defs

/-!
# Pendant-Leaf Padding and Unit-Rate Poincaré Transfer (Lemma 2.1)

Given a finite simple graph `G = (V, E)` of maximum degree at most `Δ` and a list assignment
`L : V → Finset C`, we attach `Δ - G.degree v` fresh degree-1 pendant vertices to each
`v : V`, assigning each pendant attached to `v` the same list `L v`.

Every original vertex attains exact degree `Δ` while keeping the same neighborhood edge density
`zDensity`, every pendant vertex has degree `1` and `zDensity = 0`, and every proper coloring
of `(G, L)` has the exact same number `∏ v, ((L v).card - 1) ^ (Δ - G.degree v)` of proper
extensions to the padded instance. Consequently, any unit-rate Poincaré inequality on the
padded instance transfers directly to `(G, L)` with no loss in constant.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section PaddedGraph

variable {V C : Type*} [Fintype V]

/-- Vertex set of the pendant-padded graph: original vertices `V` plus `Δ - G.degree v`
pendant leaves attached to each `v : V`. -/
abbrev PaddedVertex (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :=
  V ⊕ (Σ v : V, Fin (Δ - G.degree v))

/-- The pendant-padded graph `F` obtained from `G` by attaching `Δ - G.degree v`
degree-1 leaves to each vertex `v : V`. -/
def paddedGraph (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    SimpleGraph (PaddedVertex G Δ) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl v, Sum.inr p => v = p.1
    | Sum.inr p, Sum.inl v => v = p.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | p) (v | q) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | p) h
    · exact G.loopless.irrefl u h
    · exact h⟩

instance instDecidableRelPaddedGraph [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    DecidableRel (paddedGraph G Δ).Adj := fun x y =>
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl v, Sum.inr p => inferInstanceAs (Decidable (v = p.1))
  | Sum.inr p, Sum.inl v => inferInstanceAs (Decidable (v = p.1))
  | Sum.inr _, Sum.inr _ => isFalse id

@[simp] lemma paddedGraph_adj_inl_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (u v : V) :
    (paddedGraph G Δ).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] lemma paddedGraph_adj_inl_inr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (v : V) (p : Σ w : V, Fin (Δ - G.degree w)) :
    (paddedGraph G Δ).Adj (Sum.inl v) (Sum.inr p) ↔ v = p.1 := Iff.rfl

@[simp] lemma paddedGraph_adj_inr_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (p : Σ w : V, Fin (Δ - G.degree w)) (v : V) :
    (paddedGraph G Δ).Adj (Sum.inr p) (Sum.inl v) ↔ v = p.1 := Iff.rfl

@[simp] lemma paddedGraph_adj_inr_inr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (p q : Σ w : V, Fin (Δ - G.degree w)) :
    (paddedGraph G Δ).Adj (Sum.inr p) (Sum.inr q) ↔ False := Iff.rfl

/-- List assignment on the pendant-padded graph: each original vertex `v` and each pendant
attached to `v` receives the list `L v`. -/
def paddedList (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C) :
    PaddedVertex G Δ → Finset C
  | Sum.inl v => L v
  | Sum.inr p => L p.1

@[simp] lemma paddedList_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (v : V) :
    paddedList G Δ L (Sum.inl v) = L v := rfl

@[simp] lemma paddedList_inr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (p : Σ w : V, Fin (Δ - G.degree w)) :
    paddedList G Δ L (Sum.inr p) = L p.1 := rfl

lemma paddedList_card_ge (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    {c : ℝ} (hL : ∀ v, c ≤ ((L v).card : ℝ)) :
    ∀ x : PaddedVertex G Δ, c ≤ ((paddedList G Δ L x).card : ℝ)
  | Sum.inl v => hL v
  | Sum.inr p => hL p.1

section DegreesAndDensity

variable [DecidableEq V]

lemma paddedGraph_neighborFinset_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) :
    (paddedGraph G Δ).neighborFinset (Sum.inl v) =
      (G.neighborFinset v).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ PaddedVertex G Δ) ∪
      (Finset.univ : Finset (Fin (Δ - G.degree v))).map
        (⟨fun i => Sum.inr ⟨v, i⟩, fun _ _ h => by simpa using h⟩ :
          Fin (Δ - G.degree v) ↪ PaddedVertex G Δ) := by
  ext x
  cases x with
  | inl u =>
    simp [SimpleGraph.mem_neighborFinset]
  | inr p =>
    simp only [SimpleGraph.mem_neighborFinset, paddedGraph_adj_inl_inr, Finset.mem_union,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rcases p with ⟨w, j⟩
      intro h
      dsimp only at h
      subst h
      exact Or.inr ⟨j, rfl⟩
    · rintro (⟨_, _, h⟩ | ⟨i, h⟩)
      · exact False.elim (Sum.inl_ne_inr h)
      · exact congrArg Sigma.fst (Sum.inr.inj h)

lemma paddedGraph_neighborFinset_inr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (p : Σ w : V, Fin (Δ - G.degree w)) :
    (paddedGraph G Δ).neighborFinset (Sum.inr p) = {Sum.inl p.1} := by
  ext x
  cases x with
  | inl v =>
    simp [SimpleGraph.mem_neighborFinset]
  | inr q =>
    simp [SimpleGraph.mem_neighborFinset]

/-- Every original vertex `v` with `G.degree v ≤ Δ` has degree exactly `Δ` in `paddedGraph G Δ`. -/
theorem paddedGraph_degree_orig (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V)
    (hv : G.degree v ≤ Δ) :
    (paddedGraph G Δ).degree (Sum.inl v) = Δ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, paddedGraph_neighborFinset_inl]
  have hdisj : Disjoint
      ((G.neighborFinset v).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ PaddedVertex G Δ))
      ((Finset.univ : Finset (Fin (Δ - G.degree v))).map
        (⟨fun i => Sum.inr ⟨v, i⟩, fun _ _ h => by simpa using h⟩ :
          Fin (Δ - G.degree v) ↪ PaddedVertex G Δ)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, hEq⟩
    exact Sum.inl_ne_inr hEq.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]
  exact Nat.add_sub_of_le hv

/-- Every pendant vertex in `paddedGraph G Δ` has degree `1`. -/
theorem paddedGraph_degree_pendant (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (p : Σ w : V, Fin (Δ - G.degree w)) :
    (paddedGraph G Δ).degree (Sum.inr p) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, paddedGraph_neighborFinset_inr,
    Finset.card_singleton]

/-- If `G` has maximum degree at most `Δ` and `1 ≤ Δ`, then `paddedGraph G Δ` has maximum degree
at most `Δ`. -/
theorem paddedGraph_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) :
    ∀ x : PaddedVertex G Δ, (paddedGraph G Δ).degree x ≤ Δ
  | Sum.inl v => (paddedGraph_degree_orig G Δ v (hdeg v)).le
  | Sum.inr p => by rw [paddedGraph_degree_pendant]; exact hΔ

/-- Original vertices keep the exact same normalized neighborhood edge density `zDensity`
in the padded graph. -/
theorem paddedGraph_zDensity_orig (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) :
    zDensity (paddedGraph G Δ) Δ (Sum.inl v) = zDensity G Δ v := by
  unfold zDensity
  congr 1
  congr 1
  let SG : Set V := {u : V | G.Adj v u}
  let SF : Set (PaddedVertex G Δ) := {x : PaddedVertex G Δ | (paddedGraph G Δ).Adj (Sum.inl v) x}
  let ι : SG → SF := fun u => ⟨Sum.inl u.1, u.2⟩
  have hι : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  symm
  refine Finset.card_bij (fun e _ => Sym2.map ι e) ?_ ?_ ?_
  · intro e he
    revert he
    refine Sym2.ind ?_ e
    intro a b he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
    exact he
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective hι hEq
  · intro e he
    revert he
    refine Sym2.ind ?_ e
    intro x y he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    rcases x with ⟨u | p, hx⟩ <;> rcases y with ⟨w | q, hy⟩
    · refine ⟨s(⟨u, hx⟩, ⟨w, hy⟩), ?_, rfl⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      exact he
    · exfalso
      have h1 : u = q.1 := he
      have h2 : v = q.1 := hy
      rw [h1, ← h2] at hx
      exact G.loopless.irrefl v hx
    · exfalso
      have h1 : w = p.1 := he
      have h2 : v = p.1 := hx
      rw [h1, ← h2] at hy
      exact G.loopless.irrefl v hy
    · exact False.elim he

/-- Every pendant vertex has neighborhood edge density `zDensity = 0`. -/
theorem paddedGraph_zDensity_pendant (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (p : Σ w : V, Fin (Δ - G.degree w)) :
    zDensity (paddedGraph G Δ) Δ (Sum.inr p) = 0 := by
  unfold zDensity
  have hempty :
      ((paddedGraph G Δ).induce
        {x : PaddedVertex G Δ | (paddedGraph G Δ).Adj (Sum.inr p) x}).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    revert he
    refine Sym2.ind ?_ e
    intro x y he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    rcases x with ⟨u | q, hx⟩
    · rcases y with ⟨w | r, hy⟩
      · have hu : u = p.1 := hx
        have hw : w = p.1 := hy
        have he' : G.Adj u w := he
        rw [hu, hw] at he'
        exact G.loopless.irrefl p.1 he'
      · exact False.elim hy
    · exact False.elim hx
  rw [hempty]
  simp

end DegreesAndDensity

end PaddedGraph

section PoincareTransfer

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Greedy proper list coloring: if every vertex has list size strictly exceeding its degree,
then `Ω G L` is nonempty. -/
lemma Ω_nonempty_of_degree_lt_card (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (hcard : ∀ v, G.degree v < (L v).card) :
    (Ω G L).Nonempty := by
  rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨v₀⟩⟩
  · refine ⟨fun v => (IsEmpty.false v).elim, ?_⟩
    rw [mem_Ω_iff]
    exact ⟨fun v => (IsEmpty.false v).elim, fun u => (IsEmpty.false u).elim⟩
  · have hpos₀ : 0 < (L v₀).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hcard v₀)
    obtain ⟨c₀, _⟩ := Finset.card_pos.mp hpos₀
    have hpartial : ∀ S : Finset V,
        ∃ σ : V → C, (∀ v ∈ S, σ v ∈ L v) ∧ (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → σ u ≠ σ w) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        exact ⟨fun _ => c₀, by simp, by simp⟩
      | @insert v S hv ih =>
        obtain ⟨σ, hσL, hσAdj⟩ := ih
        let forb : Finset C := ((G.neighborFinset v) ∩ S).image σ
        have hforb_lt : forb.card < (L v).card := calc
          forb.card ≤ ((G.neighborFinset v) ∩ S).card := Finset.card_image_le
          _ ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
          _ < (L v).card := hcard v
        have hdiff_pos : 0 < ((L v) \ forb).card := by
          have hle := Finset.le_card_sdiff forb (L v)
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hdiff_pos
        rw [Finset.mem_sdiff] at hc
        refine ⟨Function.update σ v c, ?_, ?_⟩
        · intro w hw
          rw [Finset.mem_insert] at hw
          rcases hw with rfl | hwS
          · simpa using hc.1
          · have hwv : w ≠ v := fun hEq => hv (hEq ▸ hwS)
            simpa [hwv] using hσL w hwS
        · intro u hu w hw huw
          rw [Finset.mem_insert] at hu hw
          rcases hu with rfl | huS <;> rcases hw with rfl | hwS
          · exact False.elim (G.loopless.irrefl _ huw)
          · have hwu : w ≠ u := fun hEq => hv (hEq ▸ hwS)
            simp only [Function.update_self, Function.update_of_ne hwu]
            intro hEq
            apply hc.2
            exact Finset.mem_image.mpr
              ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwS⟩, hEq.symm⟩
          · have huw_ne : u ≠ w := fun hEq => hv (hEq ▸ huS)
            simp only [Function.update_of_ne huw_ne, Function.update_self]
            intro hEq
            apply hc.2
            exact Finset.mem_image.mpr
              ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huS⟩, hEq⟩
          · have huv : u ≠ v := fun hEq => hv (hEq ▸ huS)
            have hwv : w ≠ v := fun hEq => hv (hEq ▸ hwS)
            simpa [huv, hwv] using hσAdj u huS w hwS huw
    obtain ⟨σ, hσL, hσAdj⟩ := hpartial Finset.univ
    refine ⟨σ, ?_⟩
    rw [mem_Ω_iff]
    exact ⟨fun v => hσL v (Finset.mem_univ v),
      fun u w huw => hσAdj u (Finset.mem_univ u) w (Finset.mem_univ w) huw⟩

omit [DecidableEq V] [DecidableEq C] in
/-- Under `Δ ≥ 2`, `G.degree v ≤ Δ`, and `(L v).card ≥ (5/4) Δ`, every vertex has
`G.degree v < (L v).card`. -/
lemma degree_lt_card_of_five_quarters (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (hΔ : 2 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    ∀ v, G.degree v < (L v).card := by
  intro v
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hltR : (Δ : ℝ) < ((L v).card : ℝ) := by linarith [hL v]
  have hlt : Δ < (L v).card := Nat.cast_lt.mp hltR
  exact Nat.lt_of_le_of_lt (hdeg v) hlt

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma two_le_card_of_five_quarters (Δ : ℕ) (L : V → Finset C) (hΔ : 2 ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    ∀ v, 2 ≤ (L v).card := by
  intro v
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hltR : (2 : ℝ) ≤ ((L v).card : ℝ) := by linarith [hL v]
  exact Nat.cast_le.mp hltR

/-- Restriction of a coloring of `paddedGraph G Δ` to the original vertex set `V`. -/
def restrictColoring (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (τ : PaddedVertex G Δ → C) : V → C :=
  fun v => τ (Sum.inl v)

/-- Pullback (lift) of an observable `f : (V → C) → ℝ` along `restrictColoring`. -/
def liftFun (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (f : (V → C) → ℝ) : (PaddedVertex G Δ → C) → ℝ :=
  fun τ => f (restrictColoring G Δ τ)

/-- Available colors at a pendant leaf `p` given an original coloring `σ`. -/
def pendantAvail (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (p : Σ v : V, Fin (Δ - G.degree v)) : Finset C :=
  (L p.1).erase (σ p.1)

/-- The finite fiber of valid pendant extensions of an original coloring `σ`. -/
def pendantExt (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) : Finset ((Σ v : V, Fin (Δ - G.degree v)) → C) :=
  Fintype.piFinset (pendantAvail G Δ L σ)

/-- The constant fiber cardinality `∏ v, ((L v).card - 1) ^ (Δ - G.degree v)`. -/
def fiberCard (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C) : ℕ :=
  ∏ v : V, ((L v).card - 1) ^ (Δ - G.degree v)

lemma mem_Ω_padded_iff_sum_elim (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (ρ : (Σ v : V, Fin (Δ - G.degree v)) → C) :
    Sum.elim σ ρ ∈ Ω (paddedGraph G Δ) (paddedList G Δ L) ↔
      σ ∈ Ω G L ∧ ρ ∈ pendantExt G Δ L σ := by
  rw [mem_Ω_iff, mem_Ω_iff, pendantExt, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hL, hAdj⟩
    refine ⟨⟨fun v => hL (Sum.inl v), fun u v huv => hAdj (Sum.inl u) (Sum.inl v) huv⟩, ?_⟩
    intro p
    rw [pendantAvail, Finset.mem_erase]
    exact ⟨(hAdj (Sum.inl p.1) (Sum.inr p) rfl).symm, hL (Sum.inr p)⟩
  · rintro ⟨⟨hσL, hσAdj⟩, hρ⟩
    refine ⟨?_, ?_⟩
    · rintro (v | p)
      · exact hσL v
      · exact (Finset.mem_erase.mp (hρ p)).2
    · rintro (u | p) (v | q) huv
      · exact hσAdj u v huv
      · have hEq : u = q.1 := huv
        subst hEq
        exact (Finset.mem_erase.mp (hρ q)).1.symm
      · have hEq : v = p.1 := huv
        subst hEq
        exact (Finset.mem_erase.mp (hρ p)).1
      · exact False.elim huv

/-- Every proper coloring `σ ∈ Ω G L` has exactly `∏ v, ((L v).card - 1) ^ (Δ - G.degree v)`
proper extensions to the pendant-padded instance. -/
theorem card_pendantExt (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    {σ : V → C} (hσ : σ ∈ Ω G L) :
    (pendantExt G Δ L σ).card = fiberCard G Δ L := by
  rw [mem_Ω_iff] at hσ
  unfold pendantExt fiberCard
  rw [Fintype.card_piFinset]
  have hterm : ∀ p : Σ v : V, Fin (Δ - G.degree v),
      (pendantAvail G Δ L σ p).card = (L p.1).card - 1 := fun p => by
    unfold pendantAvail
    exact Finset.card_erase_of_mem (hσ.1 p.1)
  simp_rw [hterm]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp

omit [DecidableEq V] [DecidableEq C] in
lemma fiberCard_pos (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (hL2 : ∀ v, 2 ≤ (L v).card) :
    0 < fiberCard G Δ L := by
  unfold fiberCard
  refine Finset.prod_pos fun v _ => pow_pos ?_ _
  have := hL2 v
  omega

/-- Splitting a sum over `Ω (paddedGraph G Δ) (paddedList G Δ L)` by base coloring and pendant
extension fiber. -/
lemma sum_Ω_padded (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (g : (PaddedVertex G Δ → C) → ℝ) :
    ∑ τ ∈ Ω (paddedGraph G Δ) (paddedList G Δ L), g τ =
      ∑ σ ∈ Ω G L, ∑ ρ ∈ pendantExt G Δ L σ, g (Sum.elim σ ρ) := by
  trans ∑ x ∈ (Ω G L).sigma (pendantExt G Δ L), g (Sum.elim x.1 x.2)
  · symm
    refine Finset.sum_bij (fun x _ => Sum.elim x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨σ, ρ⟩ hx
      rw [Finset.mem_sigma] at hx
      exact (mem_Ω_padded_iff_sum_elim G Δ L σ ρ).mpr hx
    · rintro ⟨σ₁, ρ₁⟩ _ ⟨σ₂, ρ₂⟩ _ hEq
      have h1 : σ₁ = σ₂ := by
        ext v
        exact congrFun hEq (Sum.inl v)
      have h2 : ρ₁ = ρ₂ := by
        ext p
        exact congrFun hEq (Sum.inr p)
      subst h1; subst h2; rfl
    · intro τ hτ
      let σ : V → C := fun v => τ (Sum.inl v)
      let ρ : (Σ v : V, Fin (Δ - G.degree v)) → C := fun p => τ (Sum.inr p)
      have hEq : Sum.elim σ ρ = τ := by
        ext (v | p) <;> rfl
      refine ⟨⟨σ, ρ⟩, ?_, hEq⟩
      rw [Finset.mem_sigma]
      exact (mem_Ω_padded_iff_sum_elim G Δ L σ ρ).mp (hEq.symm ▸ hτ)
    · intro _ _; rfl
  · exact (Finset.sum_sigma' (Ω G L) (pendantExt G Δ L) (fun σ ρ => g (Sum.elim σ ρ))).symm

/-- Exact cardinality of `Ω (paddedGraph G Δ) (paddedList G Δ L)`. -/
theorem card_Ω_padded (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C) :
    (Ω (paddedGraph G Δ) (paddedList G Δ L)).card = (Ω G L).card * fiberCard G Δ L := by
  have hbij : ((Ω G L).sigma (pendantExt G Δ L)).card =
      (Ω (paddedGraph G Δ) (paddedList G Δ L)).card := by
    refine Finset.card_bij (fun x _ => Sum.elim x.1 x.2) ?_ ?_ ?_
    · rintro ⟨σ, ρ⟩ hx
      rw [Finset.mem_sigma] at hx
      exact (mem_Ω_padded_iff_sum_elim G Δ L σ ρ).mpr hx
    · rintro ⟨σ₁, ρ₁⟩ _ ⟨σ₂, ρ₂⟩ _ hEq
      have h1 : σ₁ = σ₂ := by ext v; exact congrFun hEq (Sum.inl v)
      have h2 : ρ₁ = ρ₂ := by ext p; exact congrFun hEq (Sum.inr p)
      subst h1; subst h2; rfl
    · intro τ hτ
      let σ : V → C := fun v => τ (Sum.inl v)
      let ρ : (Σ v : V, Fin (Δ - G.degree v)) → C := fun p => τ (Sum.inr p)
      have hEq : Sum.elim σ ρ = τ := by ext (v | p) <;> rfl
      refine ⟨⟨σ, ρ⟩, ?_, hEq⟩
      rw [Finset.mem_sigma]
      exact (mem_Ω_padded_iff_sum_elim G Δ L σ ρ).mp (hEq.symm ▸ hτ)
  rw [← hbij, Finset.card_sigma]
  calc
    ∑ σ ∈ Ω G L, (pendantExt G Δ L σ).card
        = ∑ _σ ∈ Ω G L, fiberCard G Δ L := Finset.sum_congr rfl fun σ hσ => card_pendantExt G Δ L hσ
    _ = (Ω G L).card * fiberCard G Δ L := by simp

lemma Ω_padded_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (hΩ : (Ω G L).Nonempty) (hL2 : ∀ v, 2 ≤ (L v).card) :
    (Ω (paddedGraph G Δ) (paddedList G Δ L)).Nonempty := by
  rw [← Finset.card_pos, card_Ω_padded]
  exact Nat.mul_pos (Finset.card_pos.mpr hΩ) (fiberCard_pos G Δ L hL2)

/-- Lifting an observable preserves uniform expectation. -/
theorem finE_lift (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (hL2 : ∀ v, 2 ≤ (L v).card) (f : (V → C) → ℝ) :
    finE (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ f) = finE (Ω G L) f := by
  unfold finE
  rw [sum_Ω_padded, card_Ω_padded, Nat.cast_mul]
  have hsum : ∑ σ ∈ Ω G L, ∑ ρ ∈ pendantExt G Δ L σ, liftFun G Δ f (Sum.elim σ ρ) =
      (∑ σ ∈ Ω G L, f σ) * (fiberCard G Δ L : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hconst : ∀ ρ ∈ pendantExt G Δ L σ, liftFun G Δ f (Sum.elim σ ρ) = f σ := fun _ _ => rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_pendantExt G Δ L hσ,
      mul_comm]
  rw [hsum]
  have hpos : (fiberCard G Δ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fiberCard_pos G Δ L hL2).ne'
  exact mul_div_mul_right _ _ hpos

/-- Lifting an observable preserves squared `L²` norm. -/
theorem finNormSq_lift (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (hL2 : ∀ v, 2 ≤ (L v).card) (f : (V → C) → ℝ) :
    finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ f) =
      finNormSq (Ω G L) f :=
  finE_lift G Δ L hL2 (fun σ => f σ * f σ)

/-- Lifting an observable preserves variance. -/
theorem finVar_lift (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (hL2 : ∀ v, 2 ≤ (L v).card) (f : (V → C) → ℝ) :
    finVar (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ f) =
      finVar (Ω G L) f := by
  unfold finVar
  rw [finE_lift G Δ L hL2 f]
  exact finNormSq_lift G Δ L hL2 (fun σ => f σ - finE (Ω G L) f)

/-- A lifted observable does not depend on any pendant coordinate, so `Q_p (lift f) = 0`
for every pendant vertex `p` and every proper coloring `τ`. -/
theorem Qv_pendant_lift_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (p : Σ v : V, Fin (Δ - G.degree v)) (f : (V → C) → ℝ)
    {τ : PaddedVertex G Δ → C} (hτ : τ ∈ Ω (paddedGraph G Δ) (paddedList G Δ L)) :
    Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inr p) (liftFun G Δ f) τ = 0 := by
  unfold Qv Pv
  have hpos : (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inr p) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hτ (Sum.inr p)).ne'
  have hcongr : ∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inr p),
        liftFun G Δ f (recolor τ (Sum.inr p) c) =
      ∑ _c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inr p),
        liftFun G Δ f τ := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hres : restrictColoring G Δ (recolor τ (Sum.inr p) c) = restrictColoring G Δ τ := by
      ext v
      simp [restrictColoring, recolor]
    simp only [liftFun, hres]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  change liftFun G Δ f τ -
      (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inr p) : ℝ) *
        liftFun G Δ f τ /
        (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inr p) : ℝ) = 0
  rw [mul_div_cancel_left₀ _ hpos, sub_self]

lemma finNormSq_Qv_pendant_lift (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (p : Σ v : V, Fin (Δ - G.degree v)) (f : (V → C) → ℝ) :
    finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
      (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inr p) (liftFun G Δ f)) = 0 := by
  unfold finNormSq finInner finE
  have hsum : ∑ τ ∈ Ω (paddedGraph G Δ) (paddedList G Δ L),
      Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inr p) (liftFun G Δ f) τ *
      Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inr p) (liftFun G Δ f) τ = 0 := by
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Qv_pendant_lift_eq_zero G Δ L p f hτ, mul_zero]
  rw [hsum, zero_div]

omit [DecidableEq C] in
lemma restrictColoring_recolor_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (τ : PaddedVertex G Δ → C) (v : V) (c : C) :
    restrictColoring G Δ (recolor τ (Sum.inl v) c) = recolor (restrictColoring G Δ τ) v c := by
  ext w
  by_cases hw : w = v
  · subst hw; simp [restrictColoring, recolor]
  · simp [restrictColoring, recolor, hw]

/-- `P_v` on the padded graph fixes the lift of `P_v f` on `G`, hence `Q_v (lift (Q_v f)) = Q_v (lift f)`
pointwise on `Ω`. -/
lemma Qv_padded_lift_Qv_eq (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) {τ : PaddedVertex G Δ → C}
    (hτ : τ ∈ Ω (paddedGraph G Δ) (paddedList G Δ L)) :
    Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ (Qv G L v f)) τ =
      Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ f) τ := by
  unfold Qv Pv
  have hpos : (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hτ (Sum.inl v)).ne'
  have hsplit : ∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        liftFun G Δ (fun σ => f σ - Pv G L v f σ) (recolor τ (Sum.inl v) c) =
      (∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        liftFun G Δ f (recolor τ (Sum.inl v) c)) -
      (∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        Pv G L v f (restrictColoring G Δ τ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold liftFun
    dsimp only
    rw [restrictColoring_recolor_inl, Pv_recolor_same]
  change (liftFun G Δ f τ - Pv G L v f (restrictColoring G Δ τ)) -
      (∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        liftFun G Δ (fun σ => f σ - Pv G L v f σ) (recolor τ (Sum.inl v) c)) /
        (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ) =
      liftFun G Δ f τ -
      (∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        liftFun G Δ f (recolor τ (Sum.inl v) c)) /
        (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ)
  rw [hsplit, sub_div, Finset.sum_const, nsmul_eq_mul]
  change (liftFun G Δ f τ - Pv G L v f (restrictColoring G Δ τ)) -
      ((∑ c ∈ avail (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v),
        liftFun G Δ f (recolor τ (Sum.inl v) c)) /
        (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ) -
      (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ) *
        Pv G L v f (restrictColoring G Δ τ) /
        (availCard (paddedGraph G Δ) (paddedList G Δ L) τ (Sum.inl v) : ℝ)) = _
  rw [mul_div_cancel_left₀ _ hpos]
  ring

/-- Orthogonal projection contraction `‖Q_x u‖² ≤ ‖u‖²` on any graph coloring space. -/
lemma finNormSq_Qv_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (M : W → Finset C) (x : W) (u : (W → C) → ℝ) :
    finNormSq (Ω H M) (Qv H M x u) ≤ finNormSq (Ω H M) u := by
  have hpyth : finNormSq (Ω H M) (Pv H M x u) =
      finNormSq (Ω H M) u - finNormSq (Ω H M) (Qv H M x u) := by
    have hpt : (fun σ => Pv H M x u σ * Pv H M x u σ) =
        (fun σ => u σ * u σ - 2 * (u σ * Qv H M x u σ) + Qv H M x u σ * Qv H M x u σ) := by
      ext σ
      have hq : Pv H M x u σ = u σ - Qv H M x u σ := by unfold Qv; ring
      rw [hq]; ring
    have hinner : finE (Ω H M) (fun σ => u σ * Qv H M x u σ) =
        finNormSq (Ω H M) (Qv H M x u) :=
      finInner_Qv_eq_normSq H M x u
    unfold finNormSq finInner at hinner ⊢
    rw [hpt, finE_add, finE_sub, finE_smul, hinner]
    ring
  have hnn : 0 ≤ finNormSq (Ω H M) (Pv H M x u) := finNormSq_nonneg (Ω H M) (Pv H M x u)
  linarith

/-- Law of total variance for original vertices: conditioning on the extra pendant coordinates
only decreases the expected single-site conditional variance at `v`. -/
theorem finNormSq_Qv_padded_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (hL2 : ∀ v, 2 ≤ (L v).card) (v : V) (f : (V → C) → ℝ) :
    finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ f)) ≤
      finNormSq (Ω G L) (Qv G L v f) := by
  have hEq : finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ f)) =
      finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ (Qv G L v f))) := by
    unfold finNormSq finInner finE
    congr 1
    refine Finset.sum_congr rfl fun τ hτ => ?_
    dsimp only
    rw [Qv_padded_lift_Qv_eq G Δ L v f hτ]
  rw [hEq]
  calc
    finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) (liftFun G Δ (Qv G L v f)))
        ≤ finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ (Qv G L v f)) :=
          finNormSq_Qv_le (paddedGraph G Δ) (paddedList G Δ L) (Sum.inl v) _
    _ = finNormSq (Ω G L) (Qv G L v f) :=
          finNormSq_lift G Δ L hL2 (Qv G L v f)

/-- Dirichlet form comparison between the padded instance and `(G, L)`. -/
theorem finInner_Lop_padded_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (hL2 : ∀ v, 2 ≤ (L v).card) (f : (V → C) → ℝ) :
    finInner (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (liftFun G Δ f)
        (Lop (paddedGraph G Δ) (paddedList G Δ L) (liftFun G Δ f)) ≤
      finInner (Ω G L) f (Lop G L f) := by
  rw [finInner_Lop_eq_sum_normSq, finInner_Lop_eq_sum_normSq, Fintype.sum_sum_type]
  have hpendant : ∑ p : (Σ v : V, Fin (Δ - G.degree v)),
      finNormSq (Ω (paddedGraph G Δ) (paddedList G Δ L))
        (Qv (paddedGraph G Δ) (paddedList G Δ L) (Sum.inr p) (liftFun G Δ f)) = 0 :=
    Finset.sum_eq_zero fun p _ => finNormSq_Qv_pendant_lift G Δ L p f
  rw [hpendant, add_zero]
  exact Finset.sum_le_sum fun v _ => finNormSq_Qv_padded_le G Δ L hL2 v f

/-- **Lemma 2.1 (Pendant-leaf reduction).**
If the pendant-padded instance `(paddedGraph G Δ, paddedList G Δ L)` satisfies a unit-rate
Poincaré inequality with constant `κ`, then `(G, L)` satisfies the same unit-rate Poincaré
inequality with constant `κ`. -/
theorem padded_poincare_transfer (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (hΔ : 2 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) (κ : ℝ)
    (hgap : HasUnitRateGap (paddedGraph G Δ) (paddedList G Δ L) κ) :
    HasUnitRateGap G L κ := by
  have hL2 : ∀ v, 2 ≤ (L v).card := two_le_card_of_five_quarters Δ L hΔ hL
  have _hΩ : (Ω G L).Nonempty :=
    Ω_nonempty_of_degree_lt_card G L (degree_lt_card_of_five_quarters G Δ L hΔ hdeg hL)
  intro f
  calc
    κ * finVar (Ω G L) f
        = κ * finVar (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ f) := by
          rw [finVar_lift G Δ L hL2 f]
    _ ≤ finInner (Ω (paddedGraph G Δ) (paddedList G Δ L))
          (liftFun G Δ f)
          (Lop (paddedGraph G Δ) (paddedList G Δ L) (liftFun G Δ f)) :=
          hgap (liftFun G Δ f)
    _ ≤ finInner (Ω G L) f (Lop G L f) :=
          finInner_Lop_padded_le G Δ L hL2 f

end PoincareTransfer

end ColoringFiveQuarters

-- Verified axioms: [propext, Classical.choice, Quot.sound]
-- #print axioms ColoringFiveQuarters.padded_poincare_transfer
