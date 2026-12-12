import Endpoint.ExploreTreeGeometryFinal
import Endpoint.ExploreTreeTail

/-! # The three failure events for a graph search

The two exponential rates are uniform over discovery records. They account
for the exterior shadow and the singleton users, respectively. No failed test
is priced again when applying the joint support estimate.
-/

namespace Endpoint.Explore.GraphTests

open Finset Geometry Real
noncomputable section

/-- The singleton coefficient can depend on the exterior color bound without
entering the rate for the discovery tree itself. -/
def rates (M C a b : ℝ) : Bool → ℝ
  | false => 3 * M
  | true => 2 * exp 2 * C * (1 + 2*b/a + b)

theorem rates_nonneg {M C a b : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ha : 0 < a) (hb : 0 ≤ b) : ∀ j, 0 ≤ rates M C a b j := by
  intro j
  cases j <;> simp only [rates] <;> positivity

variable {V A I X T : Type*} {U : I → Type*} [Fintype V] [DecidableEq V]
  {q : ℕ} (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]
  [DecidableEq T]

/-- Total shadow contributed by a single exterior island label. -/
def islandScore (r : Log A (GraphStage q)) (Y : I → Finset V)
    (rows : ∀ i, U i → Finset V) (i : I) (z : U i) : ℝ :=
  ∑ v ∈ rows i z, shadow (shadowPartners G (Y i))
    (Y i ∩ r.success.biUnion (h.tested G)) v

/-- The event for a single fixed search outcome. -/
def Bad (r : Log A (GraphStage q)) (J : Finset I) (F : Finset V) (Y : I → Finset V)
    (rows : ∀ i, U i → Finset V) (Z : ∀ i, X → U i) (label : V → X → T) (P : Finset T)
    (M C a b : ℝ) (L : ℕ) (x : X) : Prop :=
  L < ∑ i ∈ r.found, (h.users i).card ∨
  (rates M C a b false + log 2) * L < ∑ i ∈ J, h.islandScore G r Y rows i (Z i x) ∨
  (rates M C a b true + log 2) * L < ∑ s ∈ F, h.leafScore G r F a P s (label s x)

variable [Fintype A] [DecidableEq A] {D : Finset A} {root : A}
  {r : Log A (GraphStage q)} {M C a b : ℝ} {L : ℕ}
  {Ω E : Finset X} {Z : ∀ i, X → U i} {label : V → X → T}
  {w : ∀ i, U i → ℝ} {p : V → ℝ}

/-- The complement of the bad event gives the three original graph inequalities. -/
theorem good_of_not_bad (hr : (h.search G).Reached D root r) (hv : h.Valid D)
    {J : Finset I} {F : Finset V} {Y : I → Finset V} {rows : ∀ i, U i → Finset V}
    {P : Finset T} {x : X} (hg : ¬ h.Bad G r J F Y rows Z label P M C a b L x) :
    (r.found.biUnion h.users).card ≤ L ∧
    (∑ i ∈ J, h.islandScore G r Y rows i (Z i x)) ≤ (3*M + log 2) * L ∧
    (((F.filter fun s => label s x ∈ P) ∩ leafSet G F (r.found.biUnion h.users)
      (r.found.biUnion h.island) q a).card : ℝ) +
      (∑ i ∈ r.found, edges G (F.filter fun s => label s x ∈ P) (h.island i) / q) ≤
      (2 * exp 2 * C * (1 + 2*b/a + b) + log 2) * L := by
  rw [h.found_users G hr hv, ← h.leafScore_sum G hr hv F a P (fun s => label s x)]
  exact ⟨le_of_not_gt fun e => hg (.inl e), le_of_not_gt fun e => hg (.inr (.inl e)),
    le_of_not_gt fun e => hg (.inr (.inr e))⟩

variable [DecidableEq I] [∀ i, Fintype (U i)] [Fintype T]

/-- Supply the exact terminal cost requested by the adaptive search bound.
One witness that reaches the record suffices to establish its geometry. -/
def exteriorCost (H : AtomFamily Ω Z label A) (hr : (h.search G).Reached D root r)
    (hv : h.Valid D) (hroot : (h.users root).Nonempty)
    (J : Finset I) (F : Finset V) (Y : I → Finset V)
    (rows : ∀ i, U i → Finset V) (P : Finset T) (hP : P.card ≤ 2)
    (hJ : Disjoint (r.found.biUnion H.islands) J)
    (hF : Disjoint (r.found.biUnion H.sites) F)
    (hdis : Set.PairwiseDisjoint (J : Set I) Y) (hcore : Disjoint F h.core)
    (hq : 0 < q) (hd : Bounded G q) (hξ : 0 < h.ξ) (hb : 0 ≤ b) (hsmall : b ≤ h.ξ)
    (hbd : ∀ i ∈ D, edges G (h.island i) (h.island i)ᶜ ≤ b * (q:ℝ)^2)
    (ha : 0 < a) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s ∈ F, p s ≤ C/q)
    (hY : ∀ i ∈ J, ∀ z, rows i z ⊆ Y i)
    (hh : ∀ i ∈ J, ∀ v ∈ Y i, hit (w i) (rows i) 1 v ≤ M/q)
    (hbad : ∀ x ∈ E, h.Bad G r J F Y rows Z label P M C a b L x) :
    ExteriorCost H (h.search G) r (rates M C a b) L w p E := by
  let f : Bool → ∀ i, U i → ℝ
    | false => h.islandScore G r Y rows
    | true => fun _ _ => 0
  let g : Bool → V → T → ℝ
    | false => fun _ _ => 0
    | true => h.leafScore G r F a P
  refine ⟨J,F,hJ,hF,f,g,?_,?_,?_,?_⟩
  · rintro (_|_) i z
    · exact h.shadow_score_nonneg G r _ _ _
    · exact le_rfl
  · rintro (_|_) s c
    · exact le_rfl
    · exact h.leafScore_nonneg G r F a P s c
  · rintro (_|_)
    · have hs := h.success_size_two G hr hq hξ hd hv.island_sub fun i hi =>
        (hbd i hi).trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
      have hs' := hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q (by decide : 2 ≤ 3)))
      have he := h.shadow_budget G r J Y (fun i => shadowPartners G (Y i)) M hM hq hs'
        hdis (fun i => shadowPartners_symm G (Y i)) w rows (fun i _ => hw i) hY hh
      simp only [f, g, exp_zero, sub_self, mul_zero, sum_const_zero, add_zero]
      exact he
    · simp only [f, g, exp_zero, sub_self, mul_zero, sum_const_zero, zero_add]
      exact h.leaf_budget G hr hv hroot F hcore P hP p hC hp hq ha hd hb hbd
  · intro y hy
    rcases hbad y hy with hcount | hshadow | hleaf
    · exact .inl hcount
    · exact .inr ⟨false, by simpa only [f, g, sum_const_zero, add_zero] using hshadow⟩
    · exact .inr ⟨true, by simpa only [f, g, sum_const_zero, zero_add] using hleaf⟩

end

end Endpoint.Explore.GraphTests
