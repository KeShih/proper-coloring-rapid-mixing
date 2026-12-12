import SpareOne.KernelProposal

/-! # Sampling a lazy tree flip from one uniform residue -/

open Finset ColoringFiveQuarters

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (rank : V → ℕ)

/-- Split the uniform residue into a fair coin, a vertex, and a color. -/
noncomputable def walkDecode :
    Fin (2 * Fintype.card V * q) ≃ Fin 2 × V × Fin q :=
  (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin V).symm)) (Equiv.refl _))).trans
        (Equiv.prodAssoc _ _ _)

/-- The coin value zero holds the current coloring. -/
noncomputable def walkStep (x : V → ℕ) (i : Fin (2 * Fintype.card V * q)) : V → ℕ :=
  let p := walkDecode q i
  if p.1 = 0 then x else vertexColorStep G L rank x (p.2.1, p.2.2.val)

theorem walkStep_mem {x : V → ℕ} (hx : x ∈ Ω G L)
    (i : Fin (2 * Fintype.card V * q)) :
    walkStep G L q rank x i ∈ Ω G L := by
  unfold walkStep
  dsimp only
  split
  · exact hx
  · exact vertexColorStep_mem G L rank hx _

/-- Under a uniform residue, the update realizes the lazy kernel exactly. -/
theorem walkStep_law [Nonempty V] (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hr : Function.Injective rank) {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    (∑ i : Fin (2 * Fintype.card V * q), if walkStep G L q rank x i = y then (1 : ℝ) else 0) /
        ((2 * Fintype.card V * q : ℕ) : ℝ) = kernel G L q x y := by
  let f (p : Fin 2 × V × Fin q) : ℝ :=
    if (if p.1 = 0 then x else vertexColorStep G L rank x (p.2.1, p.2.2.val)) = y
      then 1 else 0
  have count :
      (∑ p : V × Fin q, f (1, p)) =
      (((univ ×ˢ range q).filter (fun p => vertexColorStep G L rank x p = y)).card : ℝ) := by
    have hf (p : V × Fin q) : f (1,p) =
        if vertexColorStep G L rank x (p.1, p.2.val) = y then (1 : ℝ) else 0 := by simp [f]
    simp_rw [hf]
    rw [Fintype.sum_prod_type]
    symm
    calc
      _ = ∑ p ∈ univ ×ˢ range q,
          if vertexColorStep G L rank x p = y then (1 : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by rw [sum_product]; simp_rw [← Fin.sum_univ_eq_sum_range]
  have hold : (∑ p : V × Fin q, f (0,p)) =
      (Fintype.card V : ℝ) * q * (if x = y then 1 else 0) := by
    simp [f]
  change (∑ i, f (walkDecode q i)) / _ = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, hold, count,
    kernel_eq_vertexColor G L q rank hs hq hr hx hy]
  push_cast
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  have hqp : (0 : ℝ) < q := by positivity
  field_simp

end SpareOne
