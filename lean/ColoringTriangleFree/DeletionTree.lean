import ColoringTriangleFree.HardCoreSubset
import ColoringTriangleFree.HardCoreInfluenceGap
import ColoringTriangleFree.LiftBasic

/-!
# Lemma H1 (wrapper), Lemma H2 (deletion tree) and Lemma H3 (occupation weights)

* `lemma_H1`: an influence row-sum bound `C` for all induced subgraphs and all activities below
  caps `Λ_v ≤ c₊/Δ` (`c₊ ≥ 1/4`) implies the hard-core gap hypothesis `HCGap F Λ θ` with
  `θ = thetaH1 c₊ C = (3/4)(4c₊)^{-(1+C)}`.
* The deletion tree: nodes are pairs `(S, v)` (induced subgraph `F[S]`, vertex `v ∈ S`);
  `IsNode ord U r S v` says that `(S, v)` occurs in the deletion tree rooted at `(U, r)` built
  from the neighbour orderings `ord`.
* `lemma_H2`: a weight `W` on nodes with `W₋ ≤ W ≤ W₊` and
  `∑_{children} p(ω') W(ω') ≤ ρ W(ω)` gives `∑_{u ≠ r} |Ψ_ν(r → u)| ≤ (W₊/W₋) ρ/(1-ρ)`.
* `occE`: the envelope `E_{A,K,T}(w) = sup_{0 ≤ t ≤ T} w e^{1-t} (1 + K t - A w)₊`.
* `lemma_H3`: the occupation-weight criterion for `W(ω) = a(ω)(1 + k(ω) X(ω))`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section H1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma H1 (influence bound implies spectral gap).**
Let `F` have maximum degree at most `Δ ≥ 1`, caps `Λ_v ≤ c₊/Δ` with `c₊ ≥ 1/4`, and `C ≥ 0`.
If for every `U ⊆ V(F)` and all activities `0 < λ ≤ Λ` on `U` the influence matrix of the
hard-core measure on `F[U]` has absolute row sums at most `C`, then every such measure has
unit-rate gap at least `θ = (3/4)(4c₊)^{-(1+C)}`, i.e. `HCGap F Λ (thetaH1 c₊ C)`. -/
theorem lemma_H1 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (Λ : V → ℝ) (cp : ℝ) (hcp : 1 / 4 ≤ cp)
    (hΛ : ∀ v, Λ v ≤ cp / (Δ : ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hInf : ∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ), (∀ u, 0 < lam u ∧ lam u ≤ Λ u.1) →
      ∀ r : {u // u ∈ U},
        ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ C) :
    HCGap F Λ (thetaH1 cp C) := by
  intro U lam hlam g
  let H := F.induce (U : Set V)
  have hdegH : ∀ v : {u // u ∈ U}, H.degree v ≤ Δ :=
    fun v => (degree_induce_le F U v).trans (hdeg v.1)
  have hlamcp : ∀ v : {u // u ∈ U}, 0 < lam v ∧ lam v ≤ cp / (Δ : ℝ) := fun v =>
    ⟨(hlam v).1, (hlam v).2.trans (hΛ v.1)⟩
  refine hardCore_gap_of_influence H Δ hΔ hdegH cp hcp C hC hlamcp ?_ g
  intro U' t ht0 ht1 r
  let U'' : Finset V := U'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemU : ∀ w : {x // x ∈ U''}, w.1 ∈ U := by
    intro w
    rcases Finset.mem_map.mp w.2 with ⟨x, _, hEq⟩
    exact hEq ▸ x.2
  have hmemU' : ∀ w : {x // x ∈ U''}, ⟨w.1, hmemU w⟩ ∈ U' := by
    intro w
    rcases Finset.mem_map.mp w.2 with ⟨x, hx, hEq⟩
    have hxEq : x = ⟨w.1, hmemU w⟩ := Subtype.ext hEq
    exact hxEq ▸ hx
  let eEquiv : {x : {u // u ∈ U} // x ∈ U'} ≃ {w : V // w ∈ U''} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun w => ⟨⟨w.1, hmemU w⟩, hmemU' w⟩
      left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun w => by apply Subtype.ext; rfl }
  let eIso : H.induce (U' : Set {u // u ∈ U}) ≃g F.induce (U'' : Set V) :=
    { toEquiv := eEquiv
      map_rel_iff' := by intro a b; rfl }
  let lam'' : {w // w ∈ U''} → ℝ := fun w => t * lam ⟨w.1, hmemU w⟩
  have hlam'' : ∀ w : {w // w ∈ U''}, 0 < lam'' w ∧ lam'' w ≤ Λ w.1 := by
    intro w
    have hw := hlam ⟨w.1, hmemU w⟩
    refine ⟨mul_pos ht0 hw.1, ?_⟩
    calc
      t * lam ⟨w.1, hmemU w⟩ ≤ 1 * lam ⟨w.1, hmemU w⟩ :=
        mul_le_mul_of_nonneg_right ht1 hw.1.le
      _ = lam ⟨w.1, hmemU w⟩ := one_mul _
      _ ≤ Λ w.1 := hw.2
  refine Eq.trans_le ?_ (hInf U'' lam'' hlam'' (eIso r))
  refine Finset.sum_bij (fun u _ => eIso u) ?_ ?_ ?_ ?_
  · intro u hu
    have hne : u ≠ r := (Finset.mem_erase.mp hu).1
    exact Finset.mem_erase.mpr ⟨fun h => hne (eIso.injective h), Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact eIso.injective h
  · intro w hw
    have hne : w ≠ eIso r := (Finset.mem_erase.mp hw).1
    refine ⟨eIso.symm w, Finset.mem_erase.mpr ⟨fun h => hne (by rw [← h, eIso.apply_symm_apply]),
      Finset.mem_univ _⟩, eIso.apply_symm_apply w⟩
  · intro u _
    exact congrArg abs (hcInf_eq_of_iso eIso lam'' r u)

end H1

section DeletionTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A choice of an ordering of `N_{F[S]}(v)` for every pair (induced subgraph `F[S]`, vertex `v`). -/
def IsNbrOrder (F : SimpleGraph V) [DecidableRel F.Adj] (ord : Finset V → V → List V) : Prop :=
  ∀ S v, (ord S v).Nodup ∧ (ord S v).toFinset = F.neighborFinset v ∩ S

/-- Vertex set of the `i`-th child of the node `(S, v)`: delete `v` and the first `i`
neighbours of `v` in the chosen ordering. -/
def childSet (ord : Finset V → V → List V) (S : Finset V) (v : V) (i : ℕ) : Finset V :=
  S \ insert v ((ord S v).take i).toFinset

/-- Nodes of the deletion tree rooted at `(U, r)`: the root, and for every node `(S, v)` and
every `i < deg_{F[S]}(v)` the child `(S - {v, w_1, …, w_{i-1}}, w_i)`. -/
inductive IsNode (ord : Finset V → V → List V) (U : Finset V) (r : V) : Finset V → V → Prop
  | root : IsNode ord U r U r
  | child {S : Finset V} {v : V} (h : IsNode ord U r S v) (i : Fin (ord S v).length) :
      IsNode ord U r (childSet ord S v i.1) ((ord S v).get i)

/-- The nodes of the deletion tree rooted at `(U, r)` as a *type*: a node is the root or the
`i`-th child of a node.  A node of type `DNode ord U r S v` carries the label `(S, v)`; distinct
nodes may carry the same label. -/
inductive DNode (ord : Finset V → V → List V) (U : Finset V) (r : V) : Finset V → V → Type _
  | root : DNode ord U r U r
  | child {S : Finset V} {v : V} (ω : DNode ord U r S v) (i : Fin (ord S v).length) :
      DNode ord U r (childSet ord S v i.1) ((ord S v).get i)

lemma DNode.isNode {ord : Finset V → V → List V} {U : Finset V} {r : V} :
    ∀ {S : Finset V} {v : V}, DNode ord U r S v → IsNode ord U r S v
  | _, _, DNode.root => IsNode.root
  | _, _, DNode.child ω i => IsNode.child ω.isNode i

/-- Activities on `U` extended by `1` outside `U` (the extension is irrelevant: all nodes of the
deletion tree live inside `U`). -/
noncomputable def extAct (U : Finset V) (lam : {u // u ∈ U} → ℝ) : V → ℝ :=
  fun x => if hx : x ∈ U then lam ⟨x, hx⟩ else 1

/-- `X(ω) = ∑_{children ω'} p(ω')`, the total occupation probability of the children. -/
noncomputable def occX (F : SimpleGraph V) [DecidableRel F.Adj] (ord : Finset V → V → List V)
    (lam : V → ℝ) (S : Finset V) (v : V) : ℝ :=
  ∑ i : Fin (ord S v).length, xiVal F (childSet ord S v i.1) lam ((ord S v).get i)

lemma IsNode.mem_and_subset {F : SimpleGraph V} [DecidableRel F.Adj]
    {ord : Finset V → V → List V} (hord : IsNbrOrder F ord) {U : Finset V} {r : V} (hr : r ∈ U)
    {S : Finset V} {v : V} (h : IsNode ord U r S v) : v ∈ S ∧ S ⊆ U := by
  induction h with
  | root => exact ⟨hr, Finset.Subset.refl _⟩
  | @child S v _ i ih =>
    refine ⟨get_mem_step_set F (hord S v).1 (hord S v).2 i, ?_⟩
    exact (Finset.sdiff_subset).trans ih.2

lemma childSet_card_lt (ord : Finset V → V → List V) {S : Finset V} {v : V} (hv : v ∈ S)
    (i : ℕ) : (childSet ord S v i).card < S.card := by
  refine Finset.card_lt_card ?_
  refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
  have := hsub hv
  rw [childSet, Finset.mem_sdiff] at this
  exact this.2 (Finset.mem_insert_self _ _)

lemma occX_nonneg {F : SimpleGraph V} [DecidableRel F.Adj]
    {ord : Finset V → V → List V} (hord : IsNbrOrder F ord) {lam : V → ℝ} {S : Finset V}
    (hlam : ∀ w ∈ S, 0 < lam w) (v : V) : 0 ≤ occX F ord lam S v := by
  unfold occX
  refine Finset.sum_nonneg fun i _ => ?_
  exact (xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
    (get_mem_step_set F (hord S v).1 (hord S v).2 i)).le

/-- **Lemma H2 (deletion tree), subset form, weights on nodes.**  If `W₋ ≤ W ≤ W₊` on the nodes
(not merely the labels) of the deletion tree and `∑_{ω' child of ω} p(ω') W(ω') ≤ ρ W(ω)` at every node, `ρ < 1`, then the absolute
influence row sum of the root is at most `(W₊/W₋) ρ/(1-ρ)`. -/
theorem rowSum_le_of_node_weights (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Finset V) (lam : V → ℝ) (hlam : ∀ w ∈ U, 0 < lam w) (r : V) (hr : r ∈ U)
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (W : ∀ {S : Finset V} {v : V}, DNode ord U r S v → ℝ) {Wm Wp ρ : ℝ} (hWm : 0 < Wm) (hρ1 : ρ < 1)
    (hW : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v), Wm ≤ W ω ∧ W ω ≤ Wp)
    (hstep : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v),
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) lam ((ord S v).get i) * W (ω.child i) ≤ ρ * W ω) :
    rowSum F U lam r ≤ (Wp / Wm) * (ρ / (1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  -- `ρ ≥ 0`, from the contraction at the root
  have hρ0 : 0 ≤ ρ := by
    have hroot := hstep (DNode.root (ord := ord) (U := U) (r := r))
    have hnn : 0 ≤ ∑ i : Fin (ord U r).length,
        xiVal F (childSet ord U r i.1) lam ((ord U r).get i) *
          W ((DNode.root (ord := ord) (U := U) (r := r)).child i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hx := (xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
        (get_mem_step_set F (hord U r).1 (hord U r).2 i)).le
      have hWi := (hW ((DNode.root (ord := ord) (U := U) (r := r)).child i)).1
      exact mul_nonneg hx (by linarith)
    have hWr := (hW (DNode.root (ord := ord) (U := U) (r := r))).1
    by_contra hneg
    push Not at hneg
    have : ρ * W (DNode.root (ord := ord) (U := U) (r := r)) < 0 :=
      mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have key : ∀ n : ℕ, ∀ (S : Finset V) (v : V) (ω : DNode ord U r S v), S.card ≤ n →
      rowSum F S lam v ≤ (ρ / (1 - ρ)) * (W ω / Wm) := by
    intro n
    induction n with
    | zero =>
      intro S v ω hcard
      have hnode := ω.isNode
      have hv := (hnode.mem_and_subset hord hr).1
      have : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      rw [this] at hv
      exact absurd hv (Finset.notMem_empty v)
    | succ n ih =>
      intro S v ω hcard
      have hnode := ω.isNode
      obtain ⟨hv, hSU⟩ := hnode.mem_and_subset hord hr
      have hlamS : ∀ w ∈ S, 0 < lam w := fun w hw => hlam w (hSU hw)
      have hrow := rowSum_le_step F hlamS hv (hord S v).1 (hord S v).2
      have hchild : ∀ i : Fin (ord S v).length,
          xiVal F (S \ insert v ((ord S v).take i.1).toFinset) lam ((ord S v).get i) *
            (1 + rowSum F (S \ insert v ((ord S v).take i.1).toFinset) lam ((ord S v).get i)) ≤
          (1 / ((1 - ρ) * Wm)) *
            (xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
              W (ω.child i)) := by
        intro i
        have hcard_i : (childSet ord S v i.1).card ≤ n := by
          have := childSet_card_lt ord hv i.1
          omega
        have hih := ih _ _ (ω.child i) hcard_i
        have hx := (xiVal_pos F (fun w hw => hlamS w (Finset.mem_sdiff.mp hw).1)
          (get_mem_step_set F (hord S v).1 (hord S v).2 i)).le
        have hWi := (hW (ω.child i)).1
        have hone : 1 ≤ W (ω.child i) / Wm := by
          rw [le_div_iff₀ hWm]; linarith
        have hsum : 1 + rowSum F (childSet ord S v i.1) lam ((ord S v).get i) ≤
            (1 / ((1 - ρ) * Wm)) * W (ω.child i) := by
          have e : (1 / ((1 - ρ) * Wm)) * W (ω.child i) =
              W (ω.child i) / Wm +
                (ρ / (1 - ρ)) * (W (ω.child i) / Wm) := by
            field_simp
            ring
          rw [e]; linarith
        calc
          xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
              (1 + rowSum F (childSet ord S v i.1) lam ((ord S v).get i))
              ≤ xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
                ((1 / ((1 - ρ) * Wm)) * W (ω.child i)) :=
                mul_le_mul_of_nonneg_left hsum hx
          _ = (1 / ((1 - ρ) * Wm)) *
              (xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
                W (ω.child i)) := by ring
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
      rw [← Finset.mul_sum] at hsum_le
      have hstepS := hstep ω
      have hcoef : 0 ≤ 1 / ((1 - ρ) * Wm) := by positivity
      have hfin : (1 / ((1 - ρ) * Wm)) * (ρ * W ω) = (ρ / (1 - ρ)) * (W ω / Wm) := by
        field_simp
      calc
        rowSum F S lam v ≤ _ := hrow
        _ ≤ (1 / ((1 - ρ) * Wm)) *
              ∑ i : Fin (ord S v).length,
                xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
                  W (ω.child i) := hsum_le
        _ ≤ (1 / ((1 - ρ) * Wm)) * (ρ * W ω) := mul_le_mul_of_nonneg_left hstepS hcoef
        _ = (ρ / (1 - ρ)) * (W ω / Wm) := hfin
  have hroot := key U.card U r DNode.root le_rfl
  have hWr := (hW (DNode.root (ord := ord) (U := U) (r := r))).2
  have hcoef : 0 ≤ ρ / (1 - ρ) := div_nonneg hρ0 h1ρ.le
  calc
    rowSum F U lam r ≤ (ρ / (1 - ρ)) * (W DNode.root / Wm) := hroot
    _ ≤ (ρ / (1 - ρ)) * (Wp / Wm) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hWr hWm.le) hcoef
    _ = (Wp / Wm) * (ρ / (1 - ρ)) := mul_comm _ _

/-- **Lemma H2 (deletion tree), subset form, weights depending only on the label.** -/
theorem rowSum_le_of_weights (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Finset V) (lam : V → ℝ) (hlam : ∀ w ∈ U, 0 < lam w) (r : V) (hr : r ∈ U)
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (W : Finset V → V → ℝ) {Wm Wp ρ : ℝ} (hWm : 0 < Wm) (hρ1 : ρ < 1)
    (hW : ∀ S v, IsNode ord U r S v → Wm ≤ W S v ∧ W S v ≤ Wp)
    (hstep : ∀ S v, IsNode ord U r S v →
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
          W (childSet ord S v i.1) ((ord S v).get i) ≤ ρ * W S v) :
    rowSum F U lam r ≤ (Wp / Wm) * (ρ / (1 - ρ)) :=
  rowSum_le_of_node_weights F U lam hlam r hr ord hord (fun {S v} _ => W S v) hWm hρ1
    (fun {S v} ω => hW S v ω.isNode) (fun {S v} ω => hstep S v ω.isNode)

/-- **Lemma H2 (deletion tree).**
Fix `U`, positive activities `lam` on `U`, a root `r ∈ U`, and an ordering `ord` of `N_H(v)` for
every pair (induced subgraph `H = F[S]`, vertex `v`).  Let `T` be the resulting deletion tree
(`DNode ord U r S v` is the type of its nodes with label `(S, v)`), and let
`p(ω) = xiVal F S (extAct U lam) v` be the occupation probability at a node `ω` with label
`(S, v)` (see `hcMarg_eq_xiVal`).  If `W : nodes → (0, ∞)` satisfies `W₋ ≤ W ≤ W₊` and
`∑_{ω' child of ω} p(ω') W(ω') ≤ ρ W(ω)` at every node, with `ρ < 1`, then
`∑_{u ≠ r} |Ψ_ν(r → u)| ≤ (W₊/W₋) ρ/(1-ρ)` for the hard-core measure `ν` on `F[U]`. -/
theorem lemma_H2 (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Finset V) (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u) (r : {u // u ∈ U})
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (W : ∀ {S : Finset V} {v : V}, DNode ord U r.1 S v → ℝ) {Wm Wp ρ : ℝ}
    (hWm : 0 < Wm) (hρ1 : ρ < 1)
    (hW : ∀ {S : Finset V} {v : V} (ω : DNode ord U r.1 S v), Wm ≤ W ω ∧ W ω ≤ Wp)
    (hstep : ∀ {S : Finset V} {v : V} (ω : DNode ord U r.1 S v),
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) (extAct U lam) ((ord S v).get i) * W (ω.child i) ≤
          ρ * W ω) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤
      (Wp / Wm) * (ρ / (1 - ρ)) := by
  have hlamExt : ∀ w ∈ U, 0 < extAct U lam w := by
    intro w hw
    simp only [extAct, dif_pos hw]
    exact hlam ⟨w, hw⟩
  have hsum_eq :
      ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| =
        rowSum F U (extAct U lam) r.1 := by
    unfold rowSum
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      have hne : u ≠ r := (Finset.mem_erase.mp hu).1
      exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), u.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_erase] at hx
      refine ⟨⟨x, hx.2⟩, Finset.mem_erase.mpr ⟨fun h => hx.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro u hu
      have hne : r ≠ u := (Finset.mem_erase.mp hu).1.symm
      rw [hcInf_eq_subInf F U lam hlam r u hne]
      rfl
  rw [hsum_eq]
  exact rowSum_le_of_node_weights F U (extAct U lam) hlamExt r.1 r.2 ord hord W hWm hρ1 hW hstep

/-- Lemma H2 for weights that depend only on the label `(S, v)` of a node. -/
theorem lemma_H2_labels (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Finset V) (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u) (r : {u // u ∈ U})
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (W : Finset V → V → ℝ) {Wm Wp ρ : ℝ} (hWm : 0 < Wm) (hρ1 : ρ < 1)
    (hW : ∀ S v, IsNode ord U r.1 S v → Wm ≤ W S v ∧ W S v ≤ Wp)
    (hstep : ∀ S v, IsNode ord U r.1 S v →
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) (extAct U lam) ((ord S v).get i) *
          W (childSet ord S v i.1) ((ord S v).get i) ≤ ρ * W S v) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤
      (Wp / Wm) * (ρ / (1 - ρ)) :=
  lemma_H2 F U lam hlam r ord hord (fun {S v} _ => W S v) hWm hρ1
    (fun {S v} ω => hW S v ω.isNode) (fun {S v} ω => hstep S v ω.isNode)

end DeletionTree

end ColoringTriangleFree
