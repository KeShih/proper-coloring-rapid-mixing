import ColoringFiveQuarters.Consequences
import Potts.Forest.Basic

/-! # Classical zero-temperature Wang–Swendsen–Kotecký dynamics: definitions

We formalize the zero-temperature cluster dynamics of Wang, Swendsen and
Kotecký (1990) for uniformly random proper `q`-colorings of a finite simple
graph `G`. One step chooses an unordered pair of colors `a < b < q`
uniformly at random and then flips (interchanges `a` and `b` on) every
connected component of the `{a,b}`-subgraph independently with probability
`1/2`. This is a whole-pair cluster update, not a single-vertex proposal;
there is no temperature (only proper colorings carry weight) and no extra
laziness.

* `support x a b` is the set of vertices colored `a` or `b`;
* `comp G x a b v` is the connected component of `v` in the `{a,b}`-subgraph
  `kempeGraph G x a b` (the subgraph of `G` induced on `support x a b`,
  with all other vertices isolated);
* `comps G x a b` is the family of *all* components of the subgraph induced on
  the support: trees and cyclic components alike;
* `cube G x a b` is the set of states obtained from `x` by flipping a
  subfamily of `comps G x a b` (with `Potts.flip`);
* `pairKernel G a b x y = 1[y ∈ cube] / 2^{#comps}` and `pairAvg` is its action;
* `wskKernel G q = (1 / C(q,2)) Σ_{a<b<q} pairKernel G a b`.

The vertex sets of the components and the flips are written relative to the
state itself, exactly as for the active trees of the forest generator
(`Potts.trees`, `Potts.flip`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices colored `a` or `b`. -/
def support (x : V → ℕ) (a b : ℕ) : Finset V := univ.filter fun v => x v = a ∨ x v = b

/-- The connected component of `v` in the `{a,b}`-subgraph of `x`. -/
def comp (x : V → ℕ) (a b : ℕ) (v : V) : Finset V := by
  classical
  exact univ.filter fun w => (kempeGraph G x a b).Reachable v w

/-- All connected components of the subgraph of `G` induced on `support x a b`
(trees and cyclic components alike). -/
def comps (x : V → ℕ) (a b : ℕ) : Finset (Finset V) :=
  (support x a b).image (comp G x a b)

/-- The `(a,b)` cube through `x`: flip any subfamily of components. -/
def cube (x : V → ℕ) (a b : ℕ) : Finset (V → ℕ) :=
  (comps G x a b).powerset.image (Potts.flip x a b)

/-- The `(a,b)` pair kernel: every component is flipped independently with
probability `1/2`. -/
def pairKernel (a b : ℕ) (x y : V → ℕ) : ℝ :=
  if y ∈ cube G x a b then 1 / 2 ^ (comps G x a b).card else 0

/-- The action of the pair kernel: the average over the `(a,b)` cube through `x`. -/
def pairAvg (a b : ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  (∑ T ∈ (comps G x a b).powerset, f (Potts.flip x a b T)) / 2 ^ (comps G x a b).card

/-- Unordered color pairs `a < b < q`. -/
def wskPairs (q : ℕ) : Finset (ℕ × ℕ) := (range q ×ˢ range q).filter fun p => p.1 < p.2

/-- The classical zero-temperature Wang–Swendsen–Kotecký kernel on proper
`q`-colorings: a uniformly random unordered pair of colors, then an
independent fair flip of every component of the two-color subgraph. -/
def wskKernel (q : ℕ) (x y : V → ℕ) : ℝ :=
  (∑ p ∈ wskPairs q, pairKernel G p.1 p.2 x y) / (q.choose 2 : ℝ)

/-- Proper colorings with the same `{a,b}`-support as `x` and the same labels
as `x` off the support. The pair kernel is the uniform law on this fiber
(`pairKernel_eq_fiber`). -/
def fiber (q : ℕ) (x : V → ℕ) (a b : ℕ) : Finset (V → ℕ) :=
  (Ω G (unifList q)).filter fun y =>
    ∀ v, if x v = a ∨ x v = b then (y v = a ∨ y v = b) else y v = x v

/-! ### Components of the two-color subgraph -/

variable {G}
variable {x y : V → ℕ} {a b : ℕ} {D E : Finset V} {T T₀ : Finset (Finset V)} {i j v w : V}

theorem mem_support : v ∈ support x a b ↔ (x v = a ∨ x v = b) := by
  simp [support]

theorem mem_comp : w ∈ comp G x a b v ↔ (kempeGraph G x a b).Reachable v w := by
  unfold comp
  simp

theorem self_mem_comp (x : V → ℕ) (a b : ℕ) (v : V) : v ∈ comp G x a b v :=
  mem_comp.mpr (SimpleGraph.Reachable.refl v)

theorem reachable_color {u w : V} (h : (kempeGraph G x a b).Reachable u w)
    (hu : x u = a ∨ x u = b) : x w = a ∨ x w = b := by
  obtain ⟨p⟩ := h
  have hwalk : ∀ {u w : V}, (kempeGraph G x a b).Walk u w →
      (x u = a ∨ x u = b) → (x w = a ∨ x w = b) := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons _ _ _ hxy _ ih => exact fun _ => ih hxy.2.2
  exact hwalk p hu

theorem comp_eq_of_mem (h : i ∈ comp G x a b v) : comp G x a b i = comp G x a b v := by
  have h' := mem_comp.mp h
  ext w
  rw [mem_comp, mem_comp]
  exact ⟨fun h'' => h'.trans h'', fun h'' => h'.symm.trans h''⟩

theorem mem_comps : D ∈ comps G x a b ↔ ∃ v, (x v = a ∨ x v = b) ∧ comp G x a b v = D := by
  simp [comps, support]

theorem comp_mem_comps (hv : x v = a ∨ x v = b) : comp G x a b v ∈ comps G x a b :=
  mem_comps.mpr ⟨v, hv, rfl⟩

theorem comps_unique (hD : D ∈ comps G x a b) (hE : E ∈ comps G x a b)
    (hiD : i ∈ D) (hiE : i ∈ E) : D = E := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hD
  obtain ⟨w, -, rfl⟩ := mem_comps.mp hE
  rw [← comp_eq_of_mem hiD, ← comp_eq_of_mem hiE]

theorem comps_nonempty (hD : D ∈ comps G x a b) : D.Nonempty := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hD
  exact ⟨v, self_mem_comp x a b v⟩

theorem comps_color (hD : D ∈ comps G x a b) (hi : i ∈ D) : x i = a ∨ x i = b := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hD
  exact reachable_color (mem_comp.mp hi) hv

/-- Components are closed under `G`-neighbors carrying `a` or `b`. -/
theorem comps_closed (hD : D ∈ comps G x a b) (hi : i ∈ D) (hij : G.Adj i j)
    (hj : x j = a ∨ x j = b) : j ∈ D := by
  have hic := comps_color hD hi
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hD
  exact mem_comp.mpr ((mem_comp.mp hi).trans (SimpleGraph.Adj.reachable ⟨hij, hic, hj⟩))

theorem exists_comps_of_color (hi : x i = a ∨ x i = b) : ∃ D ∈ comps G x a b, i ∈ D :=
  ⟨comp G x a b i, comp_mem_comps hi, self_mem_comp x a b i⟩

/-! ### Flips keep the two-color subgraph -/

theorem kempeGraph_flip (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    kempeGraph G (Potts.flip x a b T) a b = kempeGraph G x a b := by
  ext u w
  simp only [kempeGraph, CubeCalc.flip_in_pair]

theorem comp_flip (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) (v : V) :
    comp G (Potts.flip x a b T) a b v = comp G x a b v := by
  ext w
  rw [mem_comp, mem_comp, kempeGraph_flip]

theorem support_flip (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    support (Potts.flip x a b T) a b = support x a b := by
  ext v
  rw [mem_support, mem_support, CubeCalc.flip_in_pair]

/-- Flipping any family keeps the components. -/
theorem comps_flip (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    comps G (Potts.flip x a b T) a b = comps G x a b := by
  unfold comps
  rw [support_flip]
  exact image_congr fun v _ => comp_flip x a b T v

end

end Potts.WSK
