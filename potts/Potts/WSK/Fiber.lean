import Potts.WSK.Cube

/-! # The pair update is a conditional expectation

For distinct colors `a, b < q` and a proper `q`-coloring `x`, the `(a,b)` cube
through `x` is exactly the `fiber` of `x`: the proper colorings with the same
`{a,b}`-support as `x` and the same labels off the support
(`cube_eq_fiber`). Indeed, along every edge of the two-color subgraph a proper
recoloring with the same support either keeps or swaps both end labels, so on
each component (connected and bipartite) it is one of the two
`{a,b}`-orientations; the exterior labels avoid both `a` and `b`.

Hence the pair kernel is the uniform law on the fiber (`pairKernel_eq_fiber`),
the fibers partition the proper colorings (`fiber_eq_of_mem`), and `pairAvg`
is the conditional expectation of the uniform law given the support and the
exterior labels: it is constant on fibers (`pairAvg_eq_of_mem_fiber`), equals
the fiber average (`pairAvg_eq_fiber_avg`), is idempotent (`pairAvg_idem`) and
self-adjoint (`sum_mul_pairAvg`), i.e. an orthogonal projection.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y z : V → ℕ} {a b q : ℕ}

theorem mem_fiber : y ∈ fiber G q x a b ↔ y ∈ Ω G (unifList q) ∧
    ∀ v, if x v = a ∨ x v = b then (y v = a ∨ y v = b) else y v = x v := by
  unfold fiber
  exact mem_filter

/-- Along an edge of the two-color subgraph, a proper coloring of the fiber
keeps both end labels or swaps both. -/
theorem fiber_step (hx : x ∈ Ω G (unifList q)) (hy : y ∈ fiber G q x a b)
    {u w : V} (huw : (kempeGraph G x a b).Adj u w) : (y u = x u ↔ y w = x w) := by
  obtain ⟨hyΩ, hyv⟩ := mem_fiber.mp hy
  have hxp := ((mem_Ω_iff _ _ _).mp hx).2 u w huw.1
  have hyp := ((mem_Ω_iff _ _ _).mp hyΩ).2 u w huw.1
  have hyu := hyv u
  rw [if_pos huw.2.1] at hyu
  have hyw := hyv w
  rw [if_pos huw.2.2] at hyw
  have hxu := huw.2.1
  have hxw := huw.2.2
  omega

theorem fiber_reach (hx : x ∈ Ω G (unifList q)) (hy : y ∈ fiber G q x a b)
    {u w : V} (h : (kempeGraph G x a b).Reachable u w) : (y u = x u ↔ y w = x w) := by
  obtain ⟨p⟩ := h
  have hwalk : ∀ {u w : V}, (kempeGraph G x a b).Walk u w → (y u = x u ↔ y w = x w) := by
    intro u w p
    induction p with
    | nil => exact Iff.rfl
    | cons huw _ ih => exact (fiber_step hx hy huw).trans ih
  exact hwalk p

/-- **The cube is the fiber**: flipping a subfamily of components produces exactly
the proper colorings with the same `{a,b}`-support and the same exterior labels. -/
theorem cube_eq_fiber (hx : x ∈ Ω G (unifList q)) (ha : a < q) (hb : b < q) :
    cube G x a b = fiber G q x a b := by
  ext y
  constructor
  · intro hy
    obtain ⟨T, hT, rfl⟩ := mem_cube.mp hy
    refine mem_fiber.mpr ⟨flip_mem_Ω hx ha hb hT, fun v => ?_⟩
    split_ifs with hv
    · exact (CubeCalc.flip_in_pair x a b T v).mpr hv
    · exact flip_apply_of_not_color hT hv x
  · intro hy
    have hyv := (mem_fiber.mp hy).2
    set T := (comps G x a b).filter fun D => ∃ i ∈ D, y i ≠ x i with hTdef
    have hT : T ⊆ comps G x a b := filter_subset _ _
    refine mem_cube.mpr ⟨T, hT, funext fun v => ?_⟩
    by_cases hv : x v = a ∨ x v = b
    · have hD := comp_mem_comps (G := G) hv
      have hvD := self_mem_comp (G := G) x a b v
      rw [flip_apply_of_mem_comps hT hD hvD]
      have hmem : comp G x a b v ∈ T ↔ y v ≠ x v := by
        rw [hTdef, mem_filter]
        constructor
        · rintro ⟨-, i, hi, hne⟩ heq
          exact hne ((fiber_reach hx hy (mem_comp.mp hi)).mp heq)
        · intro hne
          exact ⟨hD, v, hvD, hne⟩
      have hyv' := hyv v
      rw [if_pos hv] at hyv'
      split_ifs with hDT
      · have hne := hmem.mp hDT
        rcases hv with h | h <;> rcases hyv' with h' | h'
        · exact absurd (h'.trans h.symm) hne
        · rw [h, h', Equiv.swap_apply_left]
        · rw [h, h', Equiv.swap_apply_right]
        · exact absurd (h'.trans h.symm) hne
      · exact (not_not.mp (mt hmem.mpr hDT)).symm
    · have h := hyv v
      rw [if_neg hv] at h
      rw [flip_apply_of_not_color hT hv x, h]

/-- The fibers partition the proper colorings. -/
theorem fiber_eq_of_mem (hy : y ∈ fiber G q x a b) : fiber G q y a b = fiber G q x a b := by
  have hyv := (mem_fiber.mp hy).2
  ext z
  rw [mem_fiber, mem_fiber]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have h := hyv v
  by_cases hv : x v = a ∨ x v = b
  · rw [if_pos hv] at h
    rw [if_pos h, if_pos hv]
  · rw [if_neg hv] at h
    rw [h]

theorem self_mem_fiber (hx : x ∈ Ω G (unifList q)) : x ∈ fiber G q x a b := by
  refine mem_fiber.mpr ⟨hx, fun v => ?_⟩
  split_ifs with hv
  · exact hv
  · rfl

/-- **The pair kernel is the uniform law on the fiber** (conditional law of the
uniform measure given the `{a,b}`-support and the exterior labels). -/
theorem pairKernel_eq_fiber (hx : x ∈ Ω G (unifList q)) (hab : a ≠ b) (ha : a < q)
    (hb : b < q) (y : V → ℕ) :
    pairKernel G a b x y =
      if y ∈ fiber G q x a b then 1 / ((fiber G q x a b).card : ℝ) else 0 := by
  unfold pairKernel
  rw [← cube_eq_fiber hx ha hb, cube_card hab, Nat.cast_pow, Nat.cast_ofNat]

/-- The cube average is the fiber average (conditional expectation). -/
theorem pairAvg_eq_fiber_avg (hx : x ∈ Ω G (unifList q)) (hab : a ≠ b) (ha : a < q)
    (hb : b < q) (f : (V → ℕ) → ℝ) :
    pairAvg G a b f x = (∑ y ∈ fiber G q x a b, f y) / ((fiber G q x a b).card : ℝ) := by
  rw [← cube_eq_fiber hx ha hb, cube_card hab, Nat.cast_pow, Nat.cast_ofNat, cube,
    sum_image (flip_injOn_comps hab)]
  rfl

/-- The conditional expectation is measurable: constant on each fiber. -/
theorem pairAvg_eq_of_mem_fiber (hx : x ∈ Ω G (unifList q)) (ha : a < q) (hb : b < q) (hy : y ∈ fiber G q x a b) (f : (V → ℕ) → ℝ) :
    pairAvg G a b f y = pairAvg G a b f x := by
  rw [← cube_eq_fiber hx ha hb] at hy
  exact pairAvg_of_mem_cube hy f

end

end Potts.WSK
