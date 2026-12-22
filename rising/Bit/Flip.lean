import Bit.Component
import Potts.Sampling.Defs

/-! A single deterministic sweep. Each output coordinate uses only the
induced component at that coordinate, with no powerset computation. -/
open Finset Potts Potts.Sampling Endpoint.Pinning.Cube
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (x : V → ℕ)
  (a b k : ℕ) (c : V → Bool)

def selected (i : V) : Prop :=
  let U := pairSet x a b
  let D := reach G U i
  i ∈ U ∧ (G.induce (↑D : Set V)).edgeFinset.card + 1 = D.card ∧
    (∀ v ∈ D, a ∈ L v ∧ b ∈ L v) ∧ D.card ≤ k ∧ Odd (D.filter (fun v => c v = true)).card

instance (i : V) : Decidable (selected G L x a b k c i) := by
  unfold selected
  dsimp only
  infer_instance

def sweep (i : V) : ℕ :=
  if selected G L x a b k c i then Equiv.swap a b (x i) else x i

lemma selected_iff (i : V) :
    selected G L x a b k c i ↔ ∃ D ∈ chosen G L x a b k c, i ∈ D := by
  let U := pairSet x a b
  let R := reach G U i
  simp only [chosen,small,Potts.trees,mem_filter,mem_trees]
  constructor
  · rintro ⟨hi,ht,hl,hk,ho⟩
    refine ⟨R, ⟨⟨⟨subset_univ _,(tree_iff hi rfl).mpr ht,?_,?_⟩,hk⟩,ho⟩,reach_self hi⟩
    · intro v hv
      exact ⟨(mem_filter.mp (reach_sub _ hv : v ∈ U)).2,hl v hv⟩
    · intro v hv j h hj
      exact reach_closed hv (mem_filter.mpr ⟨mem_univ _,hj⟩) h
  · rintro ⟨D,⟨⟨hd,hk⟩,ho⟩,hi⟩
    have hm : i ∈ U := mem_filter.mpr ⟨mem_univ _,(hd.2.2.1 i hi).1⟩
    have he : D = R := active_reach hd hi
    change i ∈ U ∧ (G.induce (↑R : Set V)).edgeFinset.card + 1 = R.card ∧
      (∀ v ∈ R, a ∈ L v ∧ b ∈ L v) ∧ R.card ≤ k ∧ Odd (R.filter (fun v => c v = true)).card
    rw [← he]
    exact ⟨hm,(tree_iff hm he).mp hd.2.1,fun v hv => (hd.2.2.1 v hv).2,hk,ho⟩

lemma sweep_eq : sweep G L x a b k c = flip x a b (chosen G L x a b k c) := by
  funext i
  simp only [sweep,Potts.flip,selected_iff]

end Bit.Decision
#print axioms Bit.Decision.sweep_eq
