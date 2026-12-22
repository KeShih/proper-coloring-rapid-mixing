import Endpoint.External.BlockDefs
import Endpoint.Geometry

/-! # The fine geometric setting of Sections 9–11

The fine islands `Y i` and the singletons `S` partition the sites. The row
bounds `geometry:rows` and the boundary bounds `eq:partition` hold at the
fine scale `η` with seed deficit `χ`. The singleton classes of Section 8
(`H'`, `B_low`, the attachment `γ_s`, the floors `a_s`) are defined from the
partition. This is the common input of the joint support estimate
(Section 9), the exploration (Section 10) and the routes (Section 11); it is
produced by `Endpoint.Geometry.nested_islands` (Section 8).
-/

open Finset

namespace Endpoint.External.Fine

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Neighbours of `v` in a set `Y`. -/
def degIn (G : SimpleGraph W) [DecidableRel G.Adj] (Y : Finset W) (v : W) : ℕ :=
  (G.neighborFinset v ∩ Y).card

/-- Edges from `A` to `B`, counted from `A`. -/
def edgesTo (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) : ℕ :=
  ∑ v ∈ A, degIn G B v

/-- The fine partition with the bounds of Lemma `lem:geometry:partition` at scale `η`. -/
structure Setting (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  N : ℕ
  Y : Fin N → Finset W
  S : Finset W
  η : ℝ
  χ : ℝ
  disjoint : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  singles : ∀ i, Disjoint (Y i) S
  cover : ∀ v, v ∈ S ∨ ∃ i, v ∈ Y i
  degree : ∀ v, G.degree v + 2 ≤ q
  ηpos : 0 < η
  ηsmall : η ≤ 1 / 2000
  χpos : 0 < χ
  size_lo : ∀ i, (1 - 2 * η) * q ≤ (Y i).card
  size_hi : ∀ i, ((Y i).card : ℝ) ≤ (1 + 2 * η) * q
  nondeg : ∀ i, ∀ y ∈ Y i, ((Y i).card : ℝ) - 1 - degIn G (Y i) y ≤ 2 * η * q
  exterior : ∀ i, ∀ y ∈ Y i, (degIn G (Y i)ᶜ y : ℝ) ≤ η * q
  attach : ∀ i, ∀ s ∈ S, (degIn G (Y i) s : ℝ) < (1 - η / 2) * q
  boundary : ∀ i, (edgesTo G (Y i) (Y i)ᶜ : ℝ) ≤ (3 + 2 / η) * χ * q ^ 2

namespace Setting

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (F : Setting G q)

/-- `H'`: singletons with fewer than `q/100` neighbours in every fine island. -/
def Hprime : Finset W := F.S.filter fun s => ∀ i, 100 * degIn G (F.Y i) s < q

/-- `B_low`: singletons with fewer than `ζ q` singleton neighbours. -/
noncomputable def low (ζ : ℝ) : Finset W := F.S.filter fun s => (degIn G F.S s : ℝ) < ζ * q

/-- The attachment `γ_s = 1 - max_i d_{Y_i}(s) / q`. -/
noncomputable def gamma (s : W) : ℝ :=
  1 - ((univ : Finset (Fin F.N)).sup fun i => degIn G (F.Y i) s : ℕ) / q

/-- The fine islands are dense blocks. -/
theorem dense (i : Fin F.N) : DenseBlock G q (F.Y i) := by
  have hη := F.ηsmall
  have hηp := F.ηpos
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨?_, ?_, ?_⟩
  · have h1 := F.size_lo i
    have h2 : (999 : ℝ) * q ≤ 1000 * (F.Y i).card := by nlinarith
    exact_mod_cast h2
  · have h1 := F.size_hi i
    have h2 : (1000 : ℝ) * (F.Y i).card ≤ 1001 * q := by nlinarith
    exact_mod_cast h2
  · intro v hv
    have h1 := F.nondeg i v hv
    unfold degIn at h1
    set c := (F.Y i).card with hc
    set d := (G.neighborFinset v ∩ F.Y i).card with hd
    by_cases h0 : c - 1 - d = 0
    · rw [h0]; simp
    · have hle : 1 + d ≤ c := by omega
      have hcast : ((c - 1 - d : ℕ) : ℝ) = (c : ℝ) - 1 - d := by
        rw [Nat.sub_sub, Nat.cast_sub hle]; push_cast; ring
      have h2 : (1000 : ℝ) * ((c - 1 - d : ℕ) : ℝ) ≤ q := by
        rw [hcast]; nlinarith
      exact_mod_cast h2

end Setting

end Endpoint.External.Fine
