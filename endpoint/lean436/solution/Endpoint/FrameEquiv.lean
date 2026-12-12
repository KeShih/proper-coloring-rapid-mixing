import Endpoint.FrameNat

/-! # Identifying the initial history states with the original colorings -/

open Finset ColoringFiveQuarters

namespace Endpoint.History.Frame

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (h : ∀ i, G.degree i < Fintype.card (Fin q))

/-- Restricting a natural-valued coloring to the finite palette uses the
range certificate at each site. Both directions preserve every color. -/
def natEquiv : ↥(initial G h).space ≃ ↥(Ω G (unifList q)) where
  toFun x := ⟨Fin.val ∘ x.val, by
    have hx := (mem_Ω_iff G (fun _ => (univ : Finset (Fin q))) x.val).mp x.property
    exact (mem_Ω_iff _ _ _).mpr ⟨fun i => mem_range.mpr (x.val i).isLt,
      fun i j hij he => hx.2 i j hij (Fin.ext he)⟩⟩
  invFun y :=
    let hy := (mem_Ω_iff G (unifList q) y.val).mp y.property
    ⟨fun i => ⟨y.val i, mem_range.mp (hy.1 i)⟩, by
      apply (mem_Ω_iff G (fun _ => (univ : Finset (Fin q))) _).mpr
      exact ⟨fun _ => mem_univ _, fun i j hij he => hy.2 i j hij (congrArg Fin.val he)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem natEquiv_apply (x : ↥(initial G h).space) :
    (natEquiv G h x).val = Fin.val ∘ x.val := rfl

@[simp] theorem natEquiv_symm_apply (y : ↥(Ω G (unifList q))) :
    Fin.val ∘ ((natEquiv G h).symm y).val = y.val := rfl

end Endpoint.History.Frame
