import Endpoint.External.Block
import Endpoint.RouteTerminal
import Endpoint.Upgrade
import Endpoint.DoubleReduction

/-! # The block field of the terminal data

`terminal_block` is the field `Endpoint.TerminalData.block` (and the
argument `hblock` of `Endpoint.TerminalEdges.ofConditionalPaths`) for the
block means `blockMean P f` and the block factor `blockC * q ^ 80`, in the
same subtype and normalisation conventions, stated under
`open scoped Classical` as in `Endpoint.Terminal`. The tree inequality
can be supplied directly, by `OrdinaryTreeBound`, by
`OrdinaryWalshCurvature`, or by the energy inputs `DoubleEnergy` and
`Palette.RemainingEnergy` of the conditional endpoint theorem (which give
the tree inequality for all spare-two lists, `DoubleEnergy.tree`). `ofConditionalPathsBlocks` is
`TerminalEdges.ofConditionalPaths` with the block estimate discharged.
-/

namespace Endpoint.External

open ColoringFiveQuarters Finset Endpoint Endpoint.Routing Endpoint.Pinning
open scoped Classical

noncomputable section

universe u

variable {W H : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The field `TerminalData.block` with `mean := blockMean P f` and
`blockFactor := blockC * q ^ 80`. -/
theorem terminal_block (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hT : TreeBound G (unifList q)) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      (blockC.{u} * (q : ℝ) ^ 80) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact block_bound P hdeg hT f

/-- The block field from the ordinary tree inequality. -/
theorem terminal_block_ordinary [Nonempty W] (htree : OrdinaryTreeBound.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      (blockC.{u} * (q : ℝ) ^ 80) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact terminal_block P hdeg (htree W G q hdeg) f

/-- The block field from the ordinary Walsh curvature condition. -/
theorem terminal_block_walsh [Nonempty W] (hW : OrdinaryWalshCurvature.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      (blockC.{u} * (q : ℝ) ^ 80) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact terminal_block_ordinary hW.tree P hdeg f

/-- The block field from the two-neighbour energy input `DoubleEnergy`. -/
theorem terminal_block_double (hD : DoubleEnergy.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      (blockC.{u} * (q : ℝ) ^ 80) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, card_range] using hdeg
  exact terminal_block P hdeg (hD.tree G (unifList q) hL) f

/-- The block field from the remaining sector energy input. -/
theorem terminal_block_remaining (hR : Palette.RemainingEnergy.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      (blockC.{u} * (q : ℝ) ^ 80) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, card_range] using hdeg
  exact terminal_block P hdeg (hR.listTreeBound G (unifList q) hL) f

/-- `TerminalEdges.ofConditionalPaths` with the block means `blockMean P f`
and the block estimate supplied by `terminal_block`. All other inputs are
those of `ofConditionalPaths`, with `B := blockC * q ^ 80`. -/
def ofConditionalPathsBlocks {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
    {t : TerminalLaw G q f p k₀} (E : TerminalEdges t) {J : ℝ} (h : E.IncidenceBound J)
    (good : Fin E.count → Fin t.lifts → Bool)
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (hT : TreeBound G (unifList q))
    {pathCount length d A : ℕ}
    (R : Paths ↥(Ω G (unifList q)) (Fin t.lifts) (Fin P.blocks) (Fin pathCount)
      length t.joint (blockMean P f))
    (g : Fin pathCount → Fin E.count)
    {T : Type*} [Fintype T] [DecidableEq T]
    (tag : Fin pathCount → T) (region : Fin t.lifts → T → Finset W)
    (moved : Fin pathCount → Finset W) (old : Fin pathCount → W → Bool)
    (bad : Finset ↥(Ω G (unifList q)))
    {M K F a : ℝ} {l : ℕ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (ha : 0 < a) (hq : 0 < q)
    (hn : (E.lifts h good).Normalized R g)
    (hs : ∀ i, (E.lifts h good).source (g i) (R.src i) ≠ 0)
    (hd : ∀ i, t.outcome (R.dst i) = E.finish (g i) (!(E.lifts h good).side (g i)))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hsize : ∀ u z, (region u z).card ≤ q * l)
    (hsub : ∀ i, moved i ⊆ region (R.dst i) (tag i))
    (hdecode : ∀ i i', R.dst i' = R.dst i → tag i' = tag i → moved i' = moved i →
      (∀ v ∈ moved i, old i' v = old i v) → g i' = g i ∧ R.src i' = R.src i)
    (hlike : ∀ i, t.joint.joint (R.src i) ≤ K * t.joint.joint (R.dst i))
    (hdraw : ∀ i,
      ∑ i' ∈ univ.filter (fun i' =>
        R.dst i' = R.dst i ∧ g i' = g i ∧ R.src i' = R.src i), R.weight i' ≤
          (2 / (a * q)) ^ (moved i).card)
    (hv : ∀ x, ((E.lifts h good).routed R g).visits x ≤ M * (1 / (Ω G (unifList q)).card))
    (hfirst : 2 * J ≤ F)
    (hlast : Fintype.card T * (2 * (J * K)) * Real.exp (4 * l / a) ≤ F)
    (henergy : 12 * (length : ℝ) * M * (blockC.{u} * (q : ℝ) ^ 80) ≤
      ((Fintype.card W : ℝ) + 1) ^ A)
    (hloss : 6 * F + 8 * J ≤ ((Fintype.card W : ℝ) + 1) ^ A)
    (herror : 8 * (J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ d) :
    TerminalData G q f p k₀ d A :=
  E.ofConditionalPaths h good R g tag region moved old bad hM hJ hK ha hq hn hs hd hμ hbad
    hsize hsub hdecode hlike hdraw hv (terminal_block P hdeg hT f) hfirst hlast henergy
    hloss herror

/-- The terminal data built by `ofConditionalPathsBlocks` uses the block
means and the block factor `blockC * q ^ 80`. -/
theorem ofConditionalPathsBlocks_block {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
    {t : TerminalLaw G q f p k₀} (E : TerminalEdges t) {J : ℝ} (h : E.IncidenceBound J)
    (good : Fin E.count → Fin t.lifts → Bool)
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (hT : TreeBound G (unifList q))
    {pathCount length d A : ℕ}
    (R : Paths ↥(Ω G (unifList q)) (Fin t.lifts) (Fin P.blocks) (Fin pathCount)
      length t.joint (blockMean P f))
    (g : Fin pathCount → Fin E.count)
    {T : Type*} [Fintype T] [DecidableEq T]
    (tag : Fin pathCount → T) (region : Fin t.lifts → T → Finset W)
    (moved : Fin pathCount → Finset W) (old : Fin pathCount → W → Bool)
    (bad : Finset ↥(Ω G (unifList q)))
    {M K F a : ℝ} {l : ℕ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (ha : 0 < a) (hq : 0 < q)
    (hn : (E.lifts h good).Normalized R g)
    (hs : ∀ i, (E.lifts h good).source (g i) (R.src i) ≠ 0)
    (hd : ∀ i, t.outcome (R.dst i) = E.finish (g i) (!(E.lifts h good).side (g i)))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hsize : ∀ u z, (region u z).card ≤ q * l)
    (hsub : ∀ i, moved i ⊆ region (R.dst i) (tag i))
    (hdecode : ∀ i i', R.dst i' = R.dst i → tag i' = tag i → moved i' = moved i →
      (∀ v ∈ moved i, old i' v = old i v) → g i' = g i ∧ R.src i' = R.src i)
    (hlike : ∀ i, t.joint.joint (R.src i) ≤ K * t.joint.joint (R.dst i))
    (hdraw : ∀ i,
      ∑ i' ∈ univ.filter (fun i' =>
        R.dst i' = R.dst i ∧ g i' = g i ∧ R.src i' = R.src i), R.weight i' ≤
          (2 / (a * q)) ^ (moved i).card)
    (hv : ∀ x, ((E.lifts h good).routed R g).visits x ≤ M * (1 / (Ω G (unifList q)).card))
    (hfirst : 2 * J ≤ F)
    (hlast : Fintype.card T * (2 * (J * K)) * Real.exp (4 * l / a) ≤ F)
    (henergy : 12 * (length : ℝ) * M * (blockC.{u} * (q : ℝ) ^ 80) ≤
      ((Fintype.card W : ℝ) + 1) ^ A)
    (hloss : 6 * F + 8 * J ≤ ((Fintype.card W : ℝ) + 1) ^ A)
    (herror : 8 * (J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ d) :
    let D := ofConditionalPathsBlocks E h good P hdeg hT R g tag region moved old bad hM hJ hK
      ha hq hn hs hd hμ hbad hsize hsub hdecode hlike hdraw hv hfirst hlast henergy hloss herror
    D.blocks = P.blocks ∧ D.blockFactor = blockC.{u} * (q : ℝ) ^ 80 := by
  exact ⟨rfl, rfl⟩

end

end Endpoint.External
