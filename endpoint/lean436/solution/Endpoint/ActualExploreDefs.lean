import Endpoint.External.DiscoveryConstants
import Endpoint.External.DiscoveryLeaves
import Endpoint.External.DiscoveryShadow

/-! # A common bad set for the ordered route exploration

Fix the geometric parameters and a single order of the block alphabet.
Each choice of the two colors and the exceptional singletons gives an
explorer, independent of the marked vertex and the input coloring.
-/

namespace Endpoint.ActualExplore

open Finset ColoringFiveQuarters External External.Discovery
open scoped Classical
noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

structure Setup (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  F : Fine.Setting G q
  ζ : ℝ
  γstar : ℝ
  ξ : ℝ
  Q : ℝ
  ζpos : 0 < ζ
  ζle : ζ ≤ 1 / 10
  γpos : 0 < γstar
  γlt : γstar < 1 / 2
  ξpos : 0 < ξ
  ξlt : ξ < 1
  Qge : 1 ≤ Q

namespace Setup

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (P : Setup G q)

def explorer (a b : ℕ) (hab : a ≠ b) (J : Finset W) (hJ : J ⊆ P.F.S \ P.F.low P.ζ) :
    Explorer G q where
  F := P.F
  ζ := P.ζ
  γstar := P.γstar
  ξ := P.ξ
  Q := P.Q
  a := a
  b := b
  Jexc := J
  order := univ.toList
  ne := hab
  ζpos := P.ζpos
  ζle := P.ζle
  γpos := P.γpos
  γlt := P.γlt
  ξpos := P.ξpos
  ξlt := P.ξlt
  Qge := P.Qge
  Jsub := hJ
  nodup := nodup_toList _
  complete := by simp

def violation (E : Explorer G q) (K : Constants) (L : ℕ) (j : W) (X : W → ℕ) : Prop :=
  L < E.Wc X j ∨ K.C3 * L < E.Ψ X j ∨ K.C4 * L < E.leafSum X j K.af

def failure (K : Constants) (L : ℕ) (a b : Fin q) (J : Finset W) (j : W) (X : W → ℕ) : Prop :=
  ∃ (hab : a.val ≠ b.val) (hJ : J ⊆ P.F.S \ P.F.low P.ζ),
    let E := P.explorer a b hab J hJ
    j ∈ E.core ∧ E.IsUser X j ∧ violation E K L j X

/-- All admissible exceptions, ordered color pairs and marked core users. -/
def bad (K : Constants) (L : ℕ) : Finset (W → ℕ) :=
  (Ω G (unifList q)).filter fun X => ∃ a b : Fin q, a ≠ b ∧
    ∃ J : Finset W, J.card ≤ K.k0 ∧ ∃ j, P.failure K L a b J j X

theorem bad_subset (K : Constants) (L : ℕ) : P.bad K L ⊆ Ω G (unifList q) :=
  filter_subset _ _

theorem no_violation (K : Constants) {L a b : ℕ} (ha : a < q) (hb : b < q)
    (hab : a ≠ b) {J : Finset W} (hJ : J ⊆ P.F.S \ P.F.low P.ζ) (hk : J.card ≤ K.k0)
    {j : W} (hj : j ∈ (P.explorer a b hab J hJ).core) {X : W → ℕ}
    (hX : X ∈ Ω G (unifList q)) (hm : X j = a ∨ X j = b) (hbad : X ∉ P.bad K L) :
    ¬ violation (P.explorer a b hab J hJ) K L j X := by
  intro h
  exact hbad (mem_filter.mpr ⟨hX, ⟨a,ha⟩, ⟨b,hb⟩, fun e => hab (congrArg Fin.val e),
    J, hk, j, hab, hJ, hj, hm, h⟩)

end Setup
end
end Endpoint.ActualExplore
