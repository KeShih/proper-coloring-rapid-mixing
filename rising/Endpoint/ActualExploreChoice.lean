import Endpoint.External.DiscoveryConstants

/-! # Uniform exploration parameters across exceptional sets -/

namespace Endpoint.ActualExplore

open Endpoint.External.Discovery

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

/-- The bounds on exploration constants are independent of the color pair,
the order of blocks and the identity of the exceptional singletons. -/
theorem choice_transfer {E E' : Explorer G q} {K : Constants}
    (h : Choice E K) (hF : E'.F = E.F) (hζ : E'.ζ = E.ζ)
    (hγ : E'.γstar = E.γstar) (hξ : E'.ξ = E.ξ) (hQ : E'.Q = E.Q)
    (hJ : E'.Jexc.card ≤ K.k0) : Choice E' K := by
  have hlam : E'.lam = E.lam := by rw [Explorer.lam, Explorer.lam, hF]
  have hℓ : E'.ℓ0 = E.ℓ0 := by rw [Explorer.ℓ0, Explorer.ℓ0, hξ]
  exact ⟨h.D0pos, h.Crel, h.Clow, h.CH, h.af, h.u, h.MT, h.MY,
    by rw [hγ]; exact h.γquarter,
    by rw [hγ]; exact h.γY,
    by rw [hγ]; exact h.MO,
    by rw [hF]; exact h.η,
    by rw [hζ, hF]; exact h.ζ,
    by rw [hF, hQ]; exact h.Q,
    by rw [hlam, hF, hξ]; exact h.lamξ,
    by rw [hlam, hF]; exact h.lamY,
    by rw [hlam, hF]; exact h.lamT,
    by rw [hQ, hlam, hℓ]; exact h.incid,
    hJ⟩

end Endpoint.ActualExplore
