import Potts.Counting.Final

/-! # Relabelling the list names (design critique, Issue 1)

`list_potts_fpras` bounds the tape length polynomially in `N = n + m + p + 2`,
where all list names lie in `range p`. The name bound `p` is a number, not a
size: lists whose names are large naturals (written with about `log p` bits)
make `p`, hence the bound, exponential in the input size.

The wrapper `finalAlgNames` first renames the names injectively into
`range |U|`, where `U = ⋃_v A v` is the set of names that occur, and then runs
`finalAlg` on `(G, A', |U|, β)`:

* `nameSet A = univ.biUnion A` is `U`;
* `nameRank A c = |{d ∈ U | d < c}|` is the rank of `c` in `U`. On `U` it is the
  order-preserving bijection `e : U ≃ Fin |U|` (`nameRank_injOn`,
  `nameRank_lt_card`); it is canonical and computed by sorting `U`, so the
  relabelling makes no choice;
* `namesList A v = (A v).image (nameRank A)` are the relabelled lists `A'`,
  with names `< |U|` and the same sizes (`card_namesList`).

Composition with `nameRank A` is a bijection `piFinset A → piFinset A'`
preserving the monochromatic edges (`mono_comp_nameRank`), so the target is
invariant (`trueZ_namesList`). Hence `list_potts_fpras_names` has the
conclusions of `list_potts_fpras` for `finalAlgNames`, with no hypothesis on the
names and the bound in `N = n + m + |U| + 2`, where `|U| ≤ Σ_v |A v|`
(`card_nameSet_le`) is at most the length of the explicit input lists.
-/

open Finset ColoringFiveQuarters Potts.Counting

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The relabelling -/

/-- The set `U = ⋃_v A v` of the names that occur in some list. -/
def nameSet (A : V → Finset ℕ) : Finset ℕ := univ.biUnion A

/-- The rank of a name in `U`: the number of names of `U` below it. -/
def nameRank (A : V → Finset ℕ) (c : ℕ) : ℕ := ((nameSet A).filter (· < c)).card

/-- The relabelled lists `A' v = (A v).image (nameRank A)`, with names `< |U|`. -/
def namesList (A : V → Finset ℕ) (v : V) : Finset ℕ := (A v).image (nameRank A)

variable (A : V → Finset ℕ)

/-- Proof: `Finset.mem_biUnion`. (S) -/
theorem mem_nameSet {v : V} {c : ℕ} (h : c ∈ A v) : c ∈ nameSet A :=
  mem_biUnion.2 ⟨v, mem_univ _, h⟩

/-- `|U| ≤ Σ_v |A v|`. Proof: `Finset.card_biUnion_le`. (S) -/
theorem card_nameSet_le : (nameSet A).card ≤ ∑ v, (A v).card :=
  card_biUnion_le

/-- The rank is strictly monotone from a name of `U`.
Proof: `{x ∈ U | x < c} ⊂ {x ∈ U | x < d}`, the name `c` witnessing the strict
inclusion (`Finset.card_lt_card`). (S) -/
theorem nameRank_lt_of_lt {c d : ℕ} (hc : c ∈ nameSet A) (hcd : c < d) :
    nameRank A c < nameRank A d := by
  unfold nameRank
  have hsub : (nameSet A).filter (· < c) ⊆ (nameSet A).filter (· < d) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hcd⟩
  exact card_lt_card ((ssubset_iff_of_subset hsub).2
    ⟨c, mem_filter.2 ⟨hc, hcd⟩, fun h => lt_irrefl c (mem_filter.1 h).2⟩)

/-- The rank is injective on `U`. Proof: trichotomy and `nameRank_lt_of_lt`. (S) -/
theorem nameRank_injOn : Set.InjOn (nameRank A) (nameSet A : Set ℕ) := by
  intro c hc d hd h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (nameRank_lt_of_lt A hc hlt).ne h
  · exact (nameRank_lt_of_lt A hd hlt).ne h.symm

/-- The rank of a name of `U` is `< |U|`.
Proof: `{x ∈ U | x < c} ⊂ U`, missing `c` (`Finset.card_lt_card`). (S) -/
theorem nameRank_lt_card {c : ℕ} (hc : c ∈ nameSet A) : nameRank A c < (nameSet A).card := by
  unfold nameRank
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨c, hc, fun h => lt_irrefl c (mem_filter.1 h).2⟩)

/-- The relabelled lists have names `< |U|`.
Proof: `Finset.mem_image`, `nameRank_lt_card`. (S) -/
theorem namesList_subset (v : V) : namesList A v ⊆ range (nameSet A).card := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
  exact mem_range.2 (nameRank_lt_card A (mem_nameSet A hd))

/-- Relabelling keeps the list sizes.
Proof: `Finset.card_image_of_injOn`, `nameRank_injOn`. (S) -/
theorem card_namesList (v : V) : (namesList A v).card = (A v).card :=
  card_image_of_injOn fun _ hc _ hd h =>
    nameRank_injOn A (mem_coe.2 (mem_nameSet A (mem_coe.1 hc)))
      (mem_coe.2 (mem_nameSet A (mem_coe.1 hd))) h

/-- Relabelling an assignment with names in `U` keeps its monochromatic edges.
Proof: `Finset.filter_congr`; on `s(u, v)`, `nameRank (x u) = nameRank (x v) ↔
x u = x v` by `nameRank_injOn`. (S) -/
theorem mono_comp_nameRank {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℕ}
    (hx : ∀ v, x v ∈ nameSet A) : mono G (nameRank A ∘ x) = mono G x := by
  unfold mono
  refine filter_congr fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, Function.comp_apply, decide_eq_true_eq]
    exact ⟨fun h => nameRank_injOn A (mem_coe.2 (hx u)) (mem_coe.2 (hx v)) h,
      fun h => by rw [h]⟩

/-- **The target is invariant under the relabelling.**
Proof: `Finset.sum_bij` along `x ↦ nameRank A ∘ x`: it maps `piFinset A` into
`piFinset A'` (`Finset.mem_image_of_mem`), is injective there
(`nameRank_injOn`, every `x v ∈ A v ⊆ U`), is onto (choose a preimage name in
`A v` for every `v`), and preserves the summand (`mono_comp_nameRank`). (S) -/
theorem trueZ_namesList (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℚ) :
    trueZ G β (namesList A) = trueZ G β A := by
  unfold trueZ
  symm
  refine sum_bij (fun x _ => nameRank A ∘ x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    exact fun v => mem_image_of_mem _ (hx v)
  · intro x hx y hy h
    rw [Fintype.mem_piFinset] at hx hy
    funext v
    exact nameRank_injOn A (mem_coe.2 (mem_nameSet A (hx v)))
      (mem_coe.2 (mem_nameSet A (hy v))) (congrFun h v)
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    have hpre : ∀ v, ∃ c ∈ A v, nameRank A c = y v := fun v => mem_image.1 (hy v)
    choose x hx hxy using hpre
    exact ⟨x, Fintype.mem_piFinset.2 hx, funext hxy⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    exact (congrArg (fun s => ∏ e ∈ s, (β e : ℝ))
      (mono_comp_nameRank A (G := G) fun v => mem_nameSet A (hx v))).symm

/-! ### The algorithm on relabelled lists -/

/-- Tape length of `finalAlgNames`: `finalLen` of the relabelled instance with
name bound `|U|`. -/
def finalLenNames (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (β : Sym2 V → ℚ) (ε δ : ℚ) : ℕ :=
  finalLen G (namesList A) (nameSet A).card β ε δ

/-- **The final algorithm with relabelled names**: rename the names of the lists
injectively into `range |U|` (`namesList`), then run `finalAlg` with name bound
`p = |U|`. -/
def finalAlgNames (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (β : Sym2 V → ℚ) (ε δ : ℚ) (w : Fin (finalLenNames G A β ε δ) → Bool) : ℝ :=
  finalAlg G (namesList A) (nameSet A).card β ε δ w

variable {A} {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℚ}

/-- The zero test that `finalAlgNames` actually runs (on the relabelled lists) is
exact. Proof: `rotorTest_zeroGraph_iff` for `A'` (sizes by `card_namesList`) and
`trueZ_namesList`. (S) -/
theorem rotorTest_namesList_iff (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ)) :
    Potts.Rotor.rotorTest (zeroGraph G β) (namesList A) = true ↔ 0 < trueZ G β A := by
  have hspare' :
      ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((namesList A v).card : ℚ) := by
    intro v
    rw [card_namesList]
    exact hspare v
  rw [rotorTest_zeroGraph_iff hβ hspare', trueZ_namesList]

end

/-- **Heterogeneous antiferromagnetic List Potts FPRAS, arbitrary names.**

For a finite simple graph `G`, explicit lists `A v` of arbitrary natural names,
rational edge factors `0 ≤ β e ≤ 1` with `Σ_{e ∋ v} (1 - β e) ≤ |A v|` at every
site, and rational `0 < ε, δ < 1`, the algorithm `finalAlgNames G A β ε δ`
(relabel the names into `range |U|`, `U = ⋃_v A v`, then run `finalAlg`) reads
a tape of `finalLenNames G A β ε δ` fair bits and
1. the zero test is exact: the rotor test on the graph of zero-weight edges
   succeeds iff `Z > 0` (also for the relabelled lists that the algorithm uses,
   `rotorTest_namesList_iff`);
2. `Z = 0` gives output `0` on every tape;
3. `Z > 0` gives a positive output on every tape;
4. `|output - Z| ≤ ε Z` with probability at least `1 - δ`;
5. the tape length is at most `2²⁵⁶ N⁸⁰ ε⁻³² (log(1/δ) + 1)`,
   `N = n + m + |U| + 2`, with no dependence on the size of the names or of the
   rationals (`|U| ≤ Σ_v |A v|`, `card_nameSet_le`).

Proof: `list_potts_fpras` for `(G, A', |U|, β)` with `A' v ⊆ range |U|`
(`namesList_subset`), the sizes `|A' v| = |A v|` (`card_namesList`) and
`Z = Z(A')` (`trueZ_namesList`) gives (2)–(5) (`finalAlgNames`, `finalLenNames`
unfold); (1) is `rotorTest_zeroGraph_iff` for `A`. (S) -/
theorem list_potts_fpras_names {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((A v).card : ℚ))
    (ε δ : ℚ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (Z : ℝ) (hZdef : Z = ∑ x ∈ Fintype.piFinset A, ∏ e ∈ mono G x, (β e : ℝ)) :
    (Potts.Rotor.rotorTest (zeroGraph G β) A = true ↔ 0 < Z) ∧
    (Z = 0 → ∀ w : Fin (finalLenNames G A β ε δ) → Bool,
      finalAlgNames G A β ε δ w = 0) ∧
    (0 < Z → ∀ w : Fin (finalLenNames G A β ε δ) → Bool,
      0 < finalAlgNames G A β ε δ w) ∧
    1 - (δ : ℝ) ≤ tapeProb (fun w : Fin (finalLenNames G A β ε δ) → Bool =>
      |finalAlgNames G A β ε δ w - Z| ≤ ε * Z) ∧
    (finalLenNames G A β ε δ : ℝ) ≤
      2 ^ 256 *
        ((Fintype.card V : ℝ) + G.edgeFinset.card + (Finset.univ.biUnion A).card + 2) ^ 80 *
        (1 / (ε : ℝ)) ^ 32 * (Real.log (1 / (δ : ℝ)) + 1) := by
  have hspare' :
      ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((namesList A v).card : ℚ) := by
    intro v
    rw [card_namesList]
    exact hspare v
  have hZ' : Z = ∑ x ∈ Fintype.piFinset (namesList A), ∏ e ∈ mono G x, (β e : ℝ) := by
    rw [hZdef]
    exact (trueZ_namesList A G β).symm
  obtain ⟨-, h2, h3, h4, h5⟩ := list_potts_fpras G (namesList A) (nameSet A).card
    (namesList_subset A) β hβ hspare' ε δ hε hε1 hδ hδ1 Z hZ'
  refine ⟨?_, h2, h3, h4, h5⟩
  rw [hZdef]
  exact rotorTest_zeroGraph_iff hβ hspare

end Potts.Final
