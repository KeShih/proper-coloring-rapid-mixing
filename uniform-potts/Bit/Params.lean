import Bit.Width
import Bit.Global

/-! Bit lengths of the subproblem parameters. The bounds depend on the
binary encoding of the precision, not on the size of its denominator. -/
open Potts Potts.Counting Potts.Final Finset
namespace Bit
namespace Fits

lemma four : Fits 2 4 := by norm_num [Fits]
lemma eight : Fits 3 8 := by norm_num [Fits]
lemma block : Fits 8 256 := by norm_num [Fits]
lemma hundred : Fits 7 100 := by norm_num [Fits]

end Fits

def parameterWidth (N K : ℕ) : ℕ :=
  100 + 10*K + 20*N + subBound N

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ} {N E D K : ℕ}

theorem width_tau (h : Control G p ε δ N E D) (he : Fits K ε) :
    Fits (K + 2 + N + 1) (tauQ V ε) := by
  have := h.size
  exact (he.div (Fits.four.mul ((Fits.nat _).add Fits.one))).mono (by omega)

theorem width_eta (h : Control G p ε δ N E D) (he : Fits K ε) :
    Fits (K + 8 + N + 2) (etaQ G ε) := by
  have := h.size
  exact (he.div (Fits.block.mul (((Fits.nat _).add (Fits.nat _)).add Fits.one))).mono (by omega)

theorem width_acc (h : Control G p ε δ N E D) (he : Fits K ε) :
    Fits (parameterWidth N K) (accQ V ε) :=
  ((width_tau h he).div Fits.eight).mono (by unfold parameterWidth; omega)

theorem width_fail (h : Control G p ε δ N E D) (hd : Fits K δ) :
    Fits (parameterWidth N K) (failQ G A β ε δ) := by
  have := h.parts (A := A) (β := β)
  exact (hd.div (Fits.nat _)).mono (by unfold parameterWidth; omega)

theorem width_rem (h : Control G p ε δ N E D) (he : Fits K ε) :
    Fits (parameterWidth N K) (lamR G A β ε) := by
  let n := Fintype.card (RP G A β ε)
  have hn : n ≤ N := card_RP_le.trans (by have := h.size; omega)
  have hm := (Fits.nat n).mul ((Fits.nat n).add Fits.one)
  have hk := Fits.eight.mul ((hm.div ((width_eta h he).pow 2)).add Fits.one)
  exact ((width_tau h he).div hk).mono (by unfold parameterWidth; omega)

theorem width_comp (h : Control G p ε δ N E D) (he : Fits K ε) (c : TComp G A β ε) :
    Fits (parameterWidth N K) (lamC G A β ε c) := by
  have hn := (card_comp_le c).trans (show Fintype.card V ≤ N by have := h.size; omega)
  have hk : Fits (7 + 6 * (Fintype.card c+1)) (Rotor.rotorK (Fintype.card c) : ℚ) := by
    unfold Rotor.rotorK
    push_cast
    exact Fits.hundred.mul (((Fits.nat _).add Fits.one).pow 6)
  exact ((width_tau h he).div (Fits.eight.mul hk)).mono (by unfold parameterWidth; omega)

end
end Bit
