import Endpoint.Thinning

/-! # Pair terms of the unrestricted-size second mask -/

open Finset
noncomputable section

namespace Endpoint.Thinning
open ReportLaw

def uncappedMass {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (s : Finset V) (r : ℝ) (x : V → Option C) (realSlots R : Finset V) (y : Index V C) : ℝ :=
  if ∀ v, (tests y v).check (x v) = true then uncapped s r realSlots R y else 0

def pairIntegral (r : ℝ) (j : ℕ) : ℝ :=
  ∫ p : ℝ in 0..r/2, 2 * (1-p) * ((1/r)^2 * (1-p/r)^(j-2))

end Endpoint.Thinning
