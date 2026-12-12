import Endpoint.External.BlockScales
import Endpoint.RouteLikelihood
import Endpoint.RoutePreimage
import Endpoint.ReleaseSwitch
import Endpoint.ReleaseMultiplicity

/-! # Shared definitions for the route comparison (Section 11)

Colourings are functions `W → C` for a colour type `C` (later `ℕ`). A pair of names `a ≠ b` is fixed.

* `pairFlip a b T x` exchanges the two names on the sites of `T`: the
  inversion `x ↦ x^T` of a two-coloured tree, and the second orientation of
  tracked sites along the second path.
* `overwrite S c x` replaces the colours on `S` by `c`.
* `Sealed G a b T x`: every site of `T` uses the pair and no user of the pair
  outside `T` is adjacent to `T`. Flipping a sealed set keeps a colouring
  proper (`pairFlip_mem`).
* `pairBoundary G a b T x`: the users of the pair outside `T` adjacent to `T`
  (the set `B_T` of the opposite lift).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Route

section Basic

variable {W C : Type*} [DecidableEq W] [DecidableEq C]

/-- Exchange the names `a, b` on the sites of `T`. -/
def pairFlip (a b : C) (T : Finset W) (x : W → C) : W → C :=
  fun v => if v ∈ T then Equiv.swap a b (x v) else x v

/-- Replace the colours on `S` by `c`. -/
def overwrite (S : Finset W) (c : W → C) (x : W → C) : W → C :=
  fun v => if v ∈ S then c v else x v

/-- `T` consists of users of the pair and is not adjacent to any other user. -/
structure Sealed (G : SimpleGraph W) (a b : C) (T : Finset W) (x : W → C) : Prop where
  uses : ∀ v ∈ T, x v = a ∨ x v = b
  sealed : ∀ v ∈ T, ∀ w, w ∉ T → G.Adj v w → x w ≠ a ∧ x w ≠ b

@[simp] lemma pairFlip_of_mem {a b : C} {T : Finset W} {x : W → C} {v : W} (h : v ∈ T) :
    pairFlip a b T x v = Equiv.swap a b (x v) := by
  simp [pairFlip, h]

@[simp] lemma pairFlip_of_not_mem {a b : C} {T : Finset W} {x : W → C} {v : W} (h : v ∉ T) :
    pairFlip a b T x v = x v := by
  simp [pairFlip, h]

omit [DecidableEq C] in
@[simp] lemma overwrite_of_mem {S : Finset W} {c x : W → C} {v : W} (h : v ∈ S) :
    overwrite S c x v = c v := by
  simp [overwrite, h]

omit [DecidableEq C] in
@[simp] lemma overwrite_of_not_mem {S : Finset W} {c x : W → C} {v : W} (h : v ∉ S) :
    overwrite S c x v = x v := by
  simp [overwrite, h]

lemma pairFlip_pairFlip (a b : C) (T : Finset W) (x : W → C) :
    pairFlip a b T (pairFlip a b T x) = x := by
  funext v
  by_cases h : v ∈ T <;> simp [pairFlip, h]

lemma pairFlip_empty (a b : C) (x : W → C) : pairFlip a b ∅ x = x := by
  funext v
  simp [pairFlip]

omit [DecidableEq C] in
lemma overwrite_empty (c x : W → C) : overwrite ∅ c x = x := by
  funext v
  simp [overwrite]

lemma swap_mem_pair {a b c : C} (h : c = a ∨ c = b) :
    Equiv.swap a b c = a ∨ Equiv.swap a b c = b := by
  rcases h with rfl | rfl
  · right; simp
  · left; simp

lemma swap_of_not_pair {a b c : C} (ha : c ≠ a) (hb : c ≠ b) : Equiv.swap a b c = c :=
  Equiv.swap_apply_of_ne_of_ne ha hb

/-- Flipping a sealed set keeps it sealed. -/
lemma Sealed.pairFlip {G : SimpleGraph W} {a b : C} {T : Finset W} {x : W → C}
    (h : Sealed G a b T x) : Sealed G a b T (pairFlip a b T x) := by
  refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩
  · rw [pairFlip_of_mem hv]
    exact swap_mem_pair (h.uses v hv)
  · rw [pairFlip_of_not_mem hw]
    exact h.sealed v hv w hw hvw

end Basic

section Proper

variable {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

/-- Inverting a sealed set keeps a colouring proper, provided both names are
listed on the set. -/
theorem pairFlip_mem {a b : C} {T : Finset W} {x : W → C} (hx : x ∈ Ω G L)
    (hT : Sealed G a b T x) (hL : ∀ v ∈ T, a ∈ L v ∧ b ∈ L v) :
    pairFlip a b T x ∈ Ω G L := by
  rw [mem_Ω_iff] at hx ⊢
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ T
    · rw [pairFlip_of_mem hv]
      rcases swap_mem_pair (hT.uses v hv) with h | h <;> rw [h]
      · exact (hL v hv).1
      · exact (hL v hv).2
    · rw [pairFlip_of_not_mem hv]
      exact hx.1 v
  · by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
    · rw [pairFlip_of_mem hu, pairFlip_of_mem hv]
      exact fun h => hx.2 u v huv ((Equiv.swap a b).injective h)
    · rw [pairFlip_of_mem hu, pairFlip_of_not_mem hv]
      obtain ⟨h1, h2⟩ := hT.sealed u hu v hv huv
      intro h
      rcases swap_mem_pair (hT.uses u hu) with h' | h' <;> rw [h'] at h
      · exact h1 h.symm
      · exact h2 h.symm
    · rw [pairFlip_of_not_mem hu, pairFlip_of_mem hv]
      obtain ⟨h1, h2⟩ := hT.sealed v hv u hu huv.symm
      intro h
      rcases swap_mem_pair (hT.uses v hv) with h' | h' <;> rw [h'] at h
      · exact h1 h
      · exact h2 h
    · rw [pairFlip_of_not_mem hu, pairFlip_of_not_mem hv]
      exact hx.2 u v huv

/-- The users of the pair outside `T` adjacent to `T`: the set `B_T`. -/
def pairBoundary (G : SimpleGraph W) [DecidableRel G.Adj] (a b : C) (T : Finset W)
    (x : W → C) : Finset W :=
  univ.filter fun w => w ∉ T ∧ (x w = a ∨ x w = b) ∧ ∃ v ∈ T, G.Adj v w

/-- The sites adjacent to `T`. -/
def nbhd (G : SimpleGraph W) [DecidableRel G.Adj] (T : Finset W) : Finset W :=
  T.biUnion fun v => G.neighborFinset v

lemma mem_pairBoundary {a b : C} {T : Finset W} {x : W → C} {w : W} :
    w ∈ pairBoundary G a b T x ↔ w ∉ T ∧ (x w = a ∨ x w = b) ∧ ∃ v ∈ T, G.Adj v w := by
  simp [pairBoundary]

lemma pairBoundary_subset_nbhd (a b : C) (T : Finset W) (x : W → C) :
    pairBoundary G a b T x ⊆ nbhd G T := by
  intro w hw
  obtain ⟨-, -, v, hv, hvw⟩ := mem_pairBoundary.mp hw
  exact mem_biUnion.mpr ⟨v, hv, (G.mem_neighborFinset v w).mpr hvw⟩

lemma nbhd_card_le {T : Finset W} {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q) :
    (nbhd G T).card ≤ q * T.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _v ∈ T, q := sum_le_sum fun v _ => by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end Proper

end Endpoint.External.Route
