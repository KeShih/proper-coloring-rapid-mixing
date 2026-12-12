import Endpoint.ExploreTreeAtomPrices
import Endpoint.ExploreTreeGeometryParameters
import Endpoint.ExploreTreeMarked
import Endpoint.ExploreTreeCode
import Endpoint.Statement

/-! # Discovery under the squared-test-function law of proper colorings -/

namespace Endpoint.Explore.BlockLayout

open Finset Real Geometry ColoringFiveQuarters
open scoped Classical
noncomputable section

variable {V I B : Type*} {U : I → Type*}
  [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype V]
  [DecidableEq I] [Fintype I] [∀ i, DecidableEq (U i)] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
  (D : BlockLayout I V B) (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}

local notation "colors" => (Ω G (unifList q))

/-- The law transferred once from the joint estimate after combining all
three failures. Legal colorings use natural-valued colors. -/
def weighted (q : ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  (f x) ^ 2 / (Ω G (unifList q)).card

def naturalLabel (q : ℕ) [NeZero q] (v : V) (x : V → ℕ) : Fin q := Fin.ofNat q (x v)

theorem naturalLabel_val [NeZero q] {x : V → ℕ} (hx : x ∈ colors) (v : V) :
    (naturalLabel q v x).val = x v :=
  Nat.mod_eq_of_lt (mem_range.mp (((mem_Ω_iff ..).mp hx).1 v))

/-- The price assumptions are per block. They follow from
`LocalPrices.of_satellites` using unforced and forced island moments.
The outer singleton discount contributes once for each exception. -/
theorem coloring_tail [NeZero q] (P : Finset (Fin q)) (hP : P.card ≤ 2) (Y : I → Finset V)
    (rows : ∀ i, U i → Finset V) (Z : ∀ i, (V → ℕ) → U i)
    (τ : Search.Schedule (D.Atom U P) (GraphStage q))
    (core : Finset V) (ξ Q : ℝ) (hQ : 1 ≤ Q) {j : V} (hj : j ∈ core)
    (hcore : ∀ c, D.region Y c ⊆ core)
    (hcover : ∀ v ∈ core, ∃ c, v ∈ D.region Y c)
    (hreg : Set.PairwiseDisjoint Set.univ (D.region Y))
    (hsite : ∀ i c, Disjoint (Y i) (D.sites c))
    (hdis : Set.PairwiseDisjoint Set.univ Y)
    (hrows : ∀ i z, rows i z ⊆ Y i)
    (huser : ∀ x ∈ colors, ∀ i v, v ∈ rows i (Z i x) ↔ v ∈ Y i ∧ naturalLabel q v x ∈ P)
    (μ : (V → ℕ) → ℝ) (w : ∀ i, U i → ℝ) (p : V → ℝ)
    (hμ : ∀ y ∈ colors, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hsupport : SupportBound colors μ Z (naturalLabel q) w p)
    (M C a b : ℝ) (L : ℕ)
    (hq : 0 < q) (hd : Bounded G q) (hξ : 0 < ξ) (hb : 0 ≤ b) (hsmall : b ≤ ξ)
    (hbd : ∀ c, edges G ((D.islands c).biUnion Y) ((D.islands c).biUnion Y)ᶜ ≤ b * (q:ℝ)^2)
    (ha : 0 < a) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hpC : ∀ s ∈ coreᶜ, p s ≤ C/q)
    (hh : ∀ i, ∀ v ∈ Y i, hit (w i) (rows i) 1 v ≤ M/q)
    (r L' : V → ℝ) (R : ℝ) (hR : 0 ≤ R) (hRQ : R ≤ Q)
    (hlam : b * R ≤ ξ) (hr₀ : ∀ x ∈ core, 0 ≤ r x)
    (hr : ∀ x ∈ core, r x ≤ R)
    (hL : ∀ c, ∀ v ∈ D.region Y c,
      ∑ x ∈ G.neighborFinset v ∩ (core \ D.region Y c), r x / q ≤ L' v)
    {J : Finset V} {δ : ℝ} {k : ℕ} (hJ : J.card ≤ k)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hlocal : D.LocalPrices P
      (fun i z => w i z * exp ((log 2 + 1) * (rows i z).card + ∑ v ∈ rows i z, L' v))
      (fun s => discount J δ p s * exp (log 2 + 1 + L' s)) rows (Function.Embedding.refl V)
      (fun v => r v / q / exp 2))
    (f : (V → ℕ) → ℝ) (ε : ℝ)
    (herr : ∀ E ⊆ colors, ∑ x ∈ E, weighted G q f x ≤ (∑ x ∈ E, μ x) + ε) :
    let tests := D.graph q P Y rows core ξ Q hQ
    (∑ x ∈ colors with naturalLabel q j x ∈ P ∧ ¬ tests.Safe G τ (D.active Z (naturalLabel q) P)
      (fun u => D.islands u.1) j Y rows Z (naturalLabel q) P M C a b L x, weighted G q f x) ≤
      (2 * (δ ^ k)⁻¹ * (r j / q)) / 2^L + ε := by
  let m := D.graph q P Y rows core ξ Q hQ
  let s := Function.Embedding.refl V
  have hrow : ∀ i i', i ≠ i' → ∀ z t, Disjoint (rows i z) (rows i' t) :=
    fun i i' hi z t => (hdis (Set.mem_univ _) (Set.mem_univ _) hi).mono (hrows i z) (hrows i' t)
  have hsep : ∀ i z c, ∀ v ∈ D.sites c, s v ∉ rows i z :=
    fun i z c v hv hm => disjoint_left.mp (hsite i c) (hrows i z hm) hv
  have hdp := discount_nonneg J hδ.le hp
  exact m.marked_tail G τ (D.family colors Z (naturalLabel q) P) (D.active Z (naturalLabel q) P)
    Y rows P hP hj (fun y _ _ ha => (D.mem_active y _).mp ha)
    (fun x _ => D.graph_valid q P Y rows core ξ Q hQ hcore hreg hrows Z (naturalLabel q) x)
    (fun x hx => D.graph_root q P Y rows core ξ Q hQ Z (naturalLabel q) x hcover
      (fun i v hy hv => (huser x hx i v).mpr ⟨hy,hv⟩) hj)
    (fun i => (D.marked_subset i).trans (subset_union_right.trans (hcore i.1)))
    hμ hw hp hsupport M C a b L hdis hq hd hξ hb hsmall (fun i => hbd i.1) ha hM hC hpC
    hrows hh r L' R hR hRQ hlam (fun _ => subset_union_left) hr
    (fun i v hv => hL i.1 v (D.positions_sub_region P Y rows hrows i hv))
    (D.alpha rows s w (discount J δ p) L') (D.weight w (discount J δ p)) _
    (D.alpha_nonneg rows s hw hdp L') (D.weight_nonneg hw hdp) (by positivity)
    (fun _ => le_rfl) (fun y _ _ hy => D.compensation colors hJ hδ hδ' hw hp y _ hy)
    (fun x hx => D.alpha_price rows s hrow hsep (r := fun v => r v / q) hlocal x
      (div_nonneg (hr₀ x hx) (Nat.cast_nonneg _))) (weighted G q f) ε herr

end
end Endpoint.Explore.BlockLayout
