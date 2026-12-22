import Endpoint.External.BlockFiber
import Endpoint.External.BlockSum
import Endpoint.External.BlockTree
import Endpoint.External.BlockGeometry

/-! # The global block-energy comparison

For an ordinary instance (`deg v + 2 ≤ q`, lists `range q`) and a block
partition into dense islands and singletons, with block means the
conditional expectations given the exteriors (`blockMean`),

  `E[departure f mean] ≤ blockC * q ^ 80 * ⟨f, Lop f⟩`,

where `blockC = max 1 (1 / islandC)` is absolute. The tree inequality is
needed only on the residual instances of the dense blocks
(`block_bound_residual`); it follows from the tree inequality of the
original instance (`treeBound_inside`, `block_bound`). With the islands of
`Geometry.nested_islands` at threshold `a ≤ 1/2000` and the leftover sites
as singletons (`ofPartition`), the estimate holds for the actual partition
(`block_bound_islands`, `nested_blocks`).
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

universe u

/-- The absolute block constant. -/
noncomputable def blockC : ℝ := max 1 (1 / islandC.{u})

theorem one_le_blockC : 1 ≤ blockC.{u} := by
  unfold blockC
  exact le_max_left _ _

theorem blockC_pos : 0 < blockC.{u} := by
  exact lt_of_lt_of_le one_pos one_le_blockC

section Bound

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- A block mean does not see the colours inside its block. -/
theorem blockMean_eq (P : BlockPartition G q) (f : (W → ℕ) → ℝ) (b : Fin P.blocks)
    {x y : ↥(Ω G (unifList q))} (h : ∀ v ∉ P.part b, x.val v = y.val v) :
    blockMean P f b x = blockMean P f b y := by
  unfold blockMean
  exact Order.project_eq G (unifList q) (P.part b) f h

/-- The residual tree inequality follows from the original one. -/
theorem residualTreeBound_of_treeBound (hT : TreeBound G (unifList q)) (S : Finset W) :
    ResidualTreeBound G q S := by
  intro x hx
  exact treeBound_inside hT S hx

/-- Every block, at every exterior: conditional variance at most
`blockC * q ^ 80` times the conditional energy of the block. -/
theorem block_fiber (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hres : ∀ b, DenseBlock G q (P.part b) → ResidualTreeBound G q (P.part b))
    (f : (W → ℕ) → ℝ) (b : Fin P.blocks) {y : W → ℕ} (hy : y ∈ Ω G (unifList q)) :
    finVar (pinned G (unifList q) (P.part b) y) f ≤
      blockC.{u} * (q : ℝ) ^ 80 *
        ∑ i ∈ P.part b, finNormSq (pinned G (unifList q) (P.part b) y) (Qv G (unifList q) i f) := by
  have hsum : 0 ≤ ∑ i ∈ P.part b,
      finNormSq (pinned G (unifList q) (P.part b) y) (Qv G (unifList q) i f) :=
    sum_nonneg fun i _ => finNormSq_nonneg _ _
  have hq80 : (0 : ℝ) ≤ (q : ℝ) ^ 80 := by positivity
  rcases P.shape b with ⟨v, hv⟩ | hS
  · have h1 := singleton_fiber hy v f
    rw [← hv] at h1
    have hq : (1 : ℝ) ≤ (q : ℝ) := by
      have := hdeg v
      exact_mod_cast (show 1 ≤ q by omega)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 80 := one_le_pow₀ hq
    have hK : (1 : ℝ) ≤ blockC.{u} * (q : ℝ) ^ 80 := by
      have := one_le_blockC.{u}
      nlinarith
    calc finVar (pinned G (unifList q) (P.part b) y) f
        ≤ ∑ i ∈ P.part b,
            finNormSq (pinned G (unifList q) (P.part b) y) (Qv G (unifList q) i f) := h1
      _ = 1 * ∑ i ∈ P.part b,
            finNormSq (pinned G (unifList q) (P.part b) y) (Qv G (unifList q) i f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hsum
  · have h1 := dense_fiber.{u} hdeg hS hy (hres b hS y hy) f
    have hK : (q : ℝ) ^ 80 / islandC.{u} ≤ blockC.{u} * (q : ℝ) ^ 80 := by
      rw [div_eq_mul_inv, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hq80
      rw [← one_div]
      exact le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_right hK hsum)

/-- **Block comparison**, assuming the tree inequality on the residual
instances of the dense blocks. -/
theorem block_bound_residual (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hres : ∀ b, DenseBlock G q (P.part b) → ResidualTreeBound G q (P.part b))
    (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have hK : (0 : ℝ) ≤ blockC.{u} * (q : ℝ) ^ 80 := by
    have := blockC_pos.{u}
    positivity
  exact block_sum (G := G) (L := unifList q) P.part P.disjoint hK f
    (fun b y hy => block_fiber P hdeg hres f b hy)

/-- **Block comparison** from the tree inequality of the original instance. -/
theorem block_bound (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hT : TreeBound G (unifList q)) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact block_bound_residual P hdeg (fun b _ => residualTreeBound_of_treeBound hT _) f

/-- The islands at threshold `a ≤ 1/2000` and the leftover singletons. -/
theorem block_bound_islands (hdeg : ∀ v, G.degree v + 2 ≤ q) (hT : TreeBound G (unifList q))
    {t a : ℝ} {I : Finset W} (hP : Geometry.Partition G q t a I) (ha : a ≤ 1 / 2000)
    (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
          (blockMean (ofPartition t a I hP ha) f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact block_bound (ofPartition t a I hP ha) hdeg hT f

/-- The partition of `Geometry.nested_islands`: its islands at the smaller
threshold `a ≤ 1/2000`, with the leftover sites as singletons, cover all
sites and satisfy the block comparison. -/
theorem nested_blocks (hdeg : ∀ v, G.degree v + 2 ≤ q) (hq : 0 < q)
    (hT : TreeBound G (unifList q)) {t a b : ℝ} (ht : 0 < t) (hta : t ≤ a / 100)
    (hab : a ≤ b) (hb : b < 1 / 10) (ha : a ≤ 1 / 2000) :
    ∃ I : Finset W, ∃ hP : Geometry.Partition G q t a I,
      Geometry.Partition G q t b I ∧
      (∀ v, ∃ c, v ∈ (ofPartition t a I hP ha).part c) ∧
      ∀ f : (W → ℕ) → ℝ,
        ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
            Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
              (blockMean (ofPartition t a I hP ha) f) x ≤
          blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  obtain ⟨I, hPa, hPb, -⟩ := Geometry.nested_islands (G := G) (k := q) hdeg hq ht hta hab hb
  exact ⟨I, hPa, hPb, ofPartition_cover hPa ha, fun f => block_bound_islands hdeg hT hPa ha f⟩

end Bound

/-- **Block comparison with an absolute constant.** -/
theorem block_bound_exists : ∃ C : ℝ, 0 < C ∧
    ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (q : ℕ) (P : BlockPartition G q), (∀ v, G.degree v + 2 ≤ q) → TreeBound G (unifList q) →
      ∀ f : (W → ℕ) → ℝ,
        ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
            Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
          C * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact ⟨blockC.{u}, blockC_pos.{u}, fun G _ q P hdeg hT f => block_bound P hdeg hT f⟩

end Endpoint.External
