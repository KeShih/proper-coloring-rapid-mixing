import Endpoint.PaletteFloor
import Endpoint.External.FineGeometry

/-! # Identifying the fine islands in the joint support experiment -/

open Finset Endpoint.Geometry Endpoint.External
open scoped Classical
noncomputable section

namespace Endpoint.PaletteFloor.Joint

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {I : Finset V} {t η : ℝ}

omit [Fintype V] [DecidableEq V] in
def index (I : Finset V) : Fin I.card ≃ ↥I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

theorem edgesTo_eq (A B : Finset V) :
    (Fine.edgesTo G A B : ℝ) = edges G A B := by
  unfold Fine.edgesTo edges
  rw [Nat.cast_sum]
  rfl

variable (hJ : Joint G q t η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
  (ht : 0 < t) (hη : 0 < η) (hη' : η ≤ 1/2000)

include hJ hdeg ht hη hη' in
/-- Use the very same representatives for the singleton sweep and the
two-scale palette bounds. The numbering also works with zero islands. -/
def fine : Fine.Setting G q where
  N := I.card
  Y i := island G q t η ((index I) i).val
  S := leftover G q t η I
  η := η
  χ := t ^ 2
  disjoint i j hne := hJ.1.disjoint _ ((index I) i).property _ ((index I) j).property
    (fun e => hne ((index I).injective (Subtype.ext e)))
  singles i := disjoint_left.mpr fun _ hx hs =>
    mem_leftover.mp hs _ ((index I) i).property hx
  cover v := by
    by_cases hs : v ∈ leftover G q t η I
    · exact Or.inl hs
    right
    rw [mem_leftover] at hs
    push Not at hs
    obtain ⟨w,hw,hv⟩ := hs
    exact ⟨(index I).symm ⟨w,hw⟩, by simpa using hv⟩
  degree := hdeg
  ηpos := hη
  ηsmall := hη'
  χpos := pow_pos ht 2
  size_lo i := (hJ.1.rows _ ((index I) i).property).1
  size_hi i := (hJ.1.rows _ ((index I) i).property).2.1
  nondeg i y hy := ((hJ.1.rows _ ((index I) i).property).2.2 y hy).1
  exterior i y hy := ((hJ.1.rows _ ((index I) i).property).2.2 y hy).2
  attach i s hs := hJ.1.attachment _ ((index I) i).property s hs
  boundary i := by
    rw [edgesTo_eq]
    exact hJ.1.boundary _ ((index I) i).property

local notation "F" => (fine hJ hdeg ht hη hη')

theorem fine_Hprime : (F).Hprime = weak G q t η I := by
  ext s
  rw [Fine.Setting.Hprime,weak,mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  have conv (v : V) : 100 * Fine.degIn G (island G q t η v) s < q ↔
      degreeIn G (island G q t η v) s < q / 100 := by
    rw [lt_div_iff₀' (by norm_num : (0:ℝ) < 100)]
    unfold degreeIn size Fine.degIn
    norm_cast
  constructor
  · intro h v hv
    apply (conv v).mp
    have H := h ((index I).symm ⟨v,hv⟩)
    simpa [fine] using H
  · intro h i
    exact (conv _).mpr (h _ ((index I) i).property)

theorem fine_low (ζ : ℝ) : (F).low ζ =
    (leftover G q t η I).filter fun s => degreeIn G (leftover G q t η I) s < ζ * q := by
  ext s
  rw [Fine.Setting.low,mem_filter,mem_filter]
  rfl

theorem fine_gamma (s : V) : (F).gamma s = separation G q I t η s := by
  unfold Fine.Setting.gamma separation
  congr 3
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup
      (f := fun v => (G.neighborFinset s ∩ island G q t η v).card) ((index I) i).property
  · refine Finset.sup_le fun v hv => ?_
    have hl := Finset.le_sup (s := univ) (f := fun i => Fine.degIn G ((F).Y i) s)
      (mem_univ ((index I).symm ⟨v,hv⟩))
    simpa [fine,Fine.degIn] using hl

theorem fine_hprime (i : Fin (F).N) :
    (Fine.edgesTo G ((F).Y i) (F).Hprime : ℝ) ≤ 5 * (F).χ * (q : ℝ)^2 := by
  rw [fine_Hprime, edgesTo_eq]
  exact hJ.2.2.2.2.2 _ ((index I) i).property

end Endpoint.PaletteFloor.Joint
