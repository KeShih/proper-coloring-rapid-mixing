import Endpoint.GeometryLow

/-! # Weak singletons with few singleton neighbors at another scale -/

open Finset Endpoint.Geometry
namespace Endpoint.PaletteFloor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {I I' : Finset V} {t a t' a' ζ : ℝ} {s : V}

/-- An auxiliary island meeting an original island has very few vertices
outside that island. A weak site cannot be in such an auxiliary island. -/
theorem low_auxiliary (hP : Partition G q t a I) (hP' : Partition G q t' a' I')
    (hq : 1000 ≤ q) (ha : a ≤ 1 / 2000) (ha' : a' ≤ 1 / 2000)
    (hz : ζ ≤ 1 / 10) (hs : s ∈ weak G q t a I)
    (hlow : degreeIn G (leftover G q t a I) s < ζ * q) :
    s ∈ leftover G q t' a' I' := by
  apply mem_leftover.mpr
  intro v hv hsv
  let Z := island G q t' a' v
  have hq' : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ := Nat.cast_nonneg (α := ℝ) q
  have haq := mul_le_mul_of_nonneg_right ha hq₀
  have haq' := mul_le_mul_of_nonneg_right ha' hq₀
  have hZ : (1 - 2 * a') * q ≤ size Z := (hP'.rows v hv).1
  have hr (x : V) (hx : x ∈ Z) : size Z - 1 - degreeIn G Z x ≤ 2 * a' * q :=
    ((hP'.rows v hv).2.2 x hx).1
  have hmany : 9 * q / 10 ≤ degreeIn G Z s := by
    linarith only [hq', haq', hZ, hr s hsv]
  have hsub : Z ⊆ leftover G q t a I := by
    intro x hx
    apply mem_leftover.mpr
    intro w hw hxw
    let Y := island G q t a w
    have hsY : degreeIn G Y s < q / 100 := (mem_filter.mp hs).2 w hw
    have hxY : degreeIn G Yᶜ x ≤ a * q := ((hP.rows w hw).2.2 x hxw).2
    have ho : degreeIn G (Z \ Y) x ≤ a * q :=
      (degreeIn_mono G (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) x).trans hxY
    have hsmall : size (Z \ Y) ≤ 1 + (2 * a' + a) * q := by
      linarith only [hr x hx, ho, split_size Z Y, degree_partition (G := G) Z Y x,
        degreeIn_le G (Z ∩ Y) x]
    have h₁ := (degreeIn_mono G (show Z ∩ Y ⊆ Y from inter_subset_right) s).trans_lt hsY
    linarith only [degree_partition (G := G) Z Y s, h₁, degreeIn_le G (Z \ Y) s,
      hsmall, hmany, hq', haq, haq']
  linarith only [hmany, degreeIn_mono G hsub s, hlow, hq', mul_le_mul_of_nonneg_right hz hq₀]

end Endpoint.PaletteFloor
