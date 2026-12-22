import Potts.Forest.Basic
import Potts.Toggle.CubeMerge
import Potts.Toggle.Trees

/-! # The toggle on one old cube: state-level bookkeeping

`pc H L w f i x a b` is the `(a,b)` summand of `cur H L w f i x`. For the
graphs `G ⊆ G'` differing by the edge `uv`, `excess` collects, at a state `z`
and a pair `(a,b)`, the contribution of `z` to
`2 Σ_{Ω⁺} (L⁻f - L⁺f)² + C⁺ - C⁻`. This file proves the facts needed to sum
`excess` over one old cube: cube constancy of `pc`, the identification of
`pairOp` with the abstract `cubeOp`, re-basing a cube, the admissibility
criterion `z ∈ Ω G' ↔ z ∈ Ω G ∧ z u ≠ z v`, and the vanishing of `excess`
where the active trees of `G` and `G'` agree (in particular away from the
pair of the endpoint labels).
-/

open Finset ColoringFiveQuarters

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

section Pc

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
  (f : (V → ℕ) → ℝ)

/-- The `(a,b)` summand of the squared current at `i`, seen from `x`. -/
def pc (i : V) (x : V → ℕ) (a b : ℕ) : ℝ :=
  ∑ S ∈ (trees H L x a b).powerset, ∑ D ∈ S,
    if Wins w S D ∧ i ∈ D then hat H L f x a b S ^ 2 / mass w D ^ 2 else 0

theorem cur_eq_sum_pc (i : V) (x : V → ℕ) :
    cur H L w f i x = ∑ p ∈ pairs L, pc H L w f i x p.1 p.2 := rfl

theorem pc_eq_cubeCur (i : V) (x : V → ℕ) (a b : ℕ) :
    pc H L w f i x a b = cubeCur (trees H L x a b) (fun T => f (flip x a b T)) w i := rfl

theorem pc_nonneg (i : V) (x : V → ℕ) (a b : ℕ) : 0 ≤ pc H L w f i x a b := by
  rw [pc_eq_cubeCur]; exact cubeCur_nonneg _ _ _ _

variable {H L w f}

theorem pairOp_flip_eq {x : V → ℕ} {a b : ℕ} {T : Finset (Finset V)}
    (hT : T ⊆ trees H L x a b) :
    pairOp H L w f (flip x a b T) a b =
      cubeOp (trees H L x a b) (fun T => f (flip x a b T)) w T :=
  pairOp_flip w f hT

theorem pc_flip (i : V) {x : V → ℕ} {a b : ℕ} {T : Finset (Finset V)}
    (hT : T ⊆ trees H L x a b) : pc H L w f i (flip x a b T) a b = pc H L w f i x a b := by
  unfold pc
  rw [trees_flip hT]
  refine sum_congr rfl fun S hS => sum_congr rfl fun D _ => ?_
  rw [hat_flip f hT (mem_powerset.mp hS), mul_pow, chi_sq, one_mul]

/-- Quantities at `x` only depend on the graph through the active trees. -/
theorem pairOp_pc_of_trees_eq {H' : SimpleGraph V} [DecidableRel H'.Adj] {x : V → ℕ}
    {a b : ℕ} (h : trees H' L x a b = trees H L x a b) :
    pairOp H' L w f x a b = pairOp H L w f x a b ∧
      ∀ i, pc H' L w f i x a b = pc H L w f i x a b := by
  have hh : ∀ S, hat H' L f x a b S = hat H L f x a b S := fun S => by
    unfold hat; rw [h]
  refine ⟨?_, fun i => ?_⟩
  · unfold pairOp; rw [h]; simp only [hh]
  · unfold pc; rw [h]; simp only [hh]

/-- Re-basing an old cube at one of its points. -/
theorem sum_rebase {x : V → ℕ} {a b : ℕ} {T₀ : Finset (Finset V)}
    (hT₀ : T₀ ⊆ trees H L x a b) (F : (V → ℕ) → ℝ) :
    ∑ T ∈ (trees H L x a b).powerset, F (flip x a b T) =
      ∑ T ∈ (trees H L (flip x a b T₀) a b).powerset, F (flip (flip x a b T₀) a b T) := by
  rw [trees_flip hT₀]
  symm
  have hsub : ∀ T ∈ (trees H L x a b).powerset, symmDiff T₀ T ∈ (trees H L x a b).powerset :=
    fun T hT => by
      refine mem_powerset.mpr fun D hD => ?_
      rcases mem_symmDiff.mp hD with h | h
      · exact hT₀ h.1
      · exact mem_powerset.mp hT h.1
  refine sum_nbij' (fun T => symmDiff T₀ T) (fun T => symmDiff T₀ T) hsub hsub
    (fun T _ => symmDiff_symmDiff_cancel_left T₀ T)
    (fun T _ => symmDiff_symmDiff_cancel_left T₀ T) fun T hT => ?_
  rw [flip_flip hT₀ (mem_powerset.mp hT)]

end Pc

/-! ### Flips at the endpoints -/

section Flip

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ} {x : V → ℕ} {a b : ℕ}

theorem flip_at (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) (i : V) :
    flip x a b T i = if ∃ D ∈ T, i ∈ D then Equiv.swap a b (x i) else x i := rfl

theorem flip_at_mem {T : Finset (Finset V)} (hT : T ⊆ trees H L x a b) {X : Finset V}
    (hX : X ∈ trees H L x a b) {i : V} (hi : i ∈ X) :
    flip x a b T i = if X ∈ T then Equiv.swap a b (x i) else x i := by
  rw [flip_at]
  by_cases hXT : X ∈ T
  · rw [if_pos ⟨X, hXT, hi⟩, if_pos hXT]
  · rw [if_neg hXT, if_neg]
    rintro ⟨D, hD, hiD⟩
    exact hXT (trees_unique (hT hD) hX hiD hi ▸ hD)

theorem flip_at_free {T : Finset (Finset V)} (hT : T ⊆ trees H L x a b) {i : V}
    (hi : ∀ D ∈ trees H L x a b, i ∉ D) : flip x a b T i = x i := by
  rw [flip_at, if_neg]
  rintro ⟨D, hD, hiD⟩
  exact hi D (hT hD) hiD

theorem flip_congr (x : V → ℕ) (a b : ℕ) {T T' : Finset (Finset V)}
    (h : ∀ i, (∃ D ∈ T, i ∈ D) ↔ (∃ D ∈ T', i ∈ D)) : flip x a b T = flip x a b T' := by
  funext i
  rw [flip_at, flip_at]
  simp only [h i]

theorem swap_eq_of_ne {p q : ℕ} (hp : p = a ∨ p = b) (hq : q = a ∨ q = b) (hpq : p ≠ q) :
    Equiv.swap a b p = q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _
  · exact absurd rfl hpq

theorem mass_pos_of_mem {w : V → ℝ} (hw : ∀ i, 0 < w i) {D : Finset V}
    (hD : D ∈ trees H L x a b) : 0 < mass w D :=
  sum_pos (fun i _ => hw i) (mem_trees_spec hD).1

end Flip

/-! ### The excess of one state -/

section Excess

variable {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  (L : V → Finset ℕ) (w : V → ℝ) (f : (V → ℕ) → ℝ)

variable (G G' u v) in
/-- Contribution of the state `z` and the pair `(a,b)` to
`2 Σ_{Ω⁺} (L⁻f - L⁺f)² + C⁺ - C⁻`. -/
def excess (a b : ℕ) (z : V → ℕ) : ℝ :=
  (if z ∈ Ω G' L then 2 * (pairOp G L w f z a b - pairOp G' L w f z a b) ^ 2 +
      (pc G' L w f u z a b + pc G' L w f v z a b) else 0) -
    (pc G L w f u z a b + pc G L w f v z a b)

theorem excess_swap (a b : ℕ) (z : V → ℕ) :
    excess G G' v u L w f a b z = excess G G' u v L w f a b z := by
  unfold excess
  rw [add_comm (pc G' L w f v z a b), add_comm (pc G L w f v z a b)]

variable {L}

theorem mem_Ω_iff_of_oneEdge (h : OneEdge G G' u v) (z : V → ℕ) :
    z ∈ Ω G' L ↔ z ∈ Ω G L ∧ z u ≠ z v := by
  simp only [mem_Ω_iff, IsProper]
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨⟨hl, fun i j hij => hn i j (h.le hij)⟩, hn u v h.adj⟩
  · rintro ⟨⟨hl, hn⟩, huv⟩
    refine ⟨hl, fun i j hij => ?_⟩
    rcases (h i j).mp hij with hij | hs
    · exact hn i j hij
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact fun e => huv e.symm

theorem excess_of_not_mem {a b : ℕ} {z : V → ℕ} (hz : z ∉ Ω G' L) :
    excess G G' u v L w f a b z = -(pc G L w f u z a b + pc G L w f v z a b) := by
  unfold excess; rw [if_neg hz]; ring

theorem excess_of_mem {a b : ℕ} {z : V → ℕ} (hz : z ∈ Ω G' L) :
    excess G G' u v L w f a b z =
      2 * (pairOp G L w f z a b - pairOp G' L w f z a b) ^ 2 +
        (pc G' L w f u z a b + pc G' L w f v z a b) -
        (pc G L w f u z a b + pc G L w f v z a b) := by
  unfold excess; rw [if_pos hz]

theorem excess_nonpos_of_not_mem {a b : ℕ} {z : V → ℕ} (hz : z ∉ Ω G' L) :
    excess G G' u v L w f a b z ≤ 0 := by
  rw [excess_of_not_mem w f hz]
  have := pc_nonneg G L w f u z a b
  have := pc_nonneg G L w f v z a b
  linarith

/-- Where the active trees agree, the state contributes nothing. -/
theorem excess_of_trees_eq {a b : ℕ} {z : V → ℕ} (hz : z ∈ Ω G' L)
    (ht : trees G' L z a b = trees G L z a b) : excess G G' u v L w f a b z = 0 := by
  obtain ⟨h1, h2⟩ := pairOp_pc_of_trees_eq (w := w) (f := f) ht
  rw [excess_of_mem w f hz, h1, h2, h2]
  ring

/-- Away from the pair of the endpoint labels nothing changes. -/
theorem excess_of_not_support (h : OneEdge G G' u v) {a b : ℕ} {z : V → ℕ}
    (hz : z ∈ Ω G L) (hs : ¬ ((z u = a ∨ z u = b) ∧ (z v = a ∨ z v = b))) :
    excess G G' u v L w f a b z = 0 := by
  have ht := trees_eq_of_not_support (L := L) h hs
  by_cases hz' : z ∈ Ω G' L
  · exact excess_of_trees_eq w f hz' ht
  · -- then `z u = z v`, so neither endpoint is in the support and no current flows
    have he : z u = z v := by
      by_contra hne
      exact hz' ((mem_Ω_iff_of_oneEdge h z).mpr ⟨hz, hne⟩)
    have hu : ¬ (z u = a ∨ z u = b) := fun hu => hs ⟨hu, he ▸ hu⟩
    have hv : ¬ (z v = a ∨ z v = b) := fun hv => hs ⟨he ▸ hv, hv⟩
    have hz0 : ∀ i, ¬ (z i = a ∨ z i = b) → pc G L w f i z a b = 0 := by
      intro i hi
      unfold pc
      refine sum_eq_zero fun S hS => sum_eq_zero fun D hD => ?_
      rw [if_neg]
      rintro ⟨-, hiD⟩
      exact hi ((mem_trees_spec (mem_powerset.mp hS hD)).2 i hiD).1
    rw [excess_of_not_mem w f hz', hz0 u hu, hz0 v hv]
    ring

end Excess

end

end Potts.Toggle
