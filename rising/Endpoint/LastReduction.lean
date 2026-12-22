import Endpoint.LastInputs

/-! # Combining the palette floor with the two remaining estimates -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.Order
open scoped Classical

namespace Endpoint

universe u

open PaletteFloor

theorem local_of_last_inputs {t η ζ : ℝ}
    (hη : 0 < η) (hη' : η ≤ coarse) (ht : 0 < t) (hta : t ≤ η/100)
    (hz : ζ ≤ 1/10)
    (hlast : ∀ α : ℝ, 0 < α → ∃ a : ℝ, 2000*a ≤ α ∧
      ∃ s : ScheduleParams a ζ, LastInputs.{u} s t η) : LocalEstimates.{u} := by
  obtain ⟨_,α,_,hα,_,hfloor⟩ := reveal_floor.{u} hη hη' ht hta hz
  obtain ⟨a,ha,s,hs⟩ := hlast α hα
  refine ⟨stepConstant (Frame.maskBudget a), s.k₀, s.p, s.p_pos, s.start, ?_⟩
  intro D
  obtain ⟨B,hB⟩ := hs D
  refine ⟨B,?_⟩
  intro r
  obtain ⟨M,J,hMJ⟩ := hB (r+3)
  obtain ⟨K,U,hKU⟩ := hfloor (r+3)
  obtain ⟨L,hL⟩ := reveal_budget s.decay_pos (max s.q₀ (Frame.maskSize a)) r
  refine ⟨M+K+L,J+U+(r+2),?_⟩
  intro W _ _ _ G _ q hdeg hlo hhi f h0 hn he
  let N := (Fintype.card W : ℝ)+1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog (i : ℕ) (hi : i ≤ M+K+L) : i * Real.log N ≤ q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Real.log_nonneg hN)).trans hlo
  have hener (i : ℕ) (hi : i ≤ J+U+(r+2)) :
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤ 1 / N ^ i :=
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN hi))
  obtain ⟨hq,hbudget⟩ := hL _ q Fintype.card_pos (hlog L (by omega))
  obtain ⟨I,hI,hf⟩ := hKU W G q hdeg (hlog K (by omega)) hhi
  have hlow := (hf f hn (hener U (by omega))).1
  obtain ⟨hmulti,d,h,hterm⟩ := hMJ W G q hdeg (hlog M (by omega)) hhi I hI f h0 hn
    (hener J (by omega))
  let S := leftover G q t η I
  let H := candidates (q := q) G S ζ
  have hex := exceptions_bound G h S α a f (r := r+2) hlow hmulti
  have hE := hbudget _ _ (hener (r+2) (by omega)) hex
  refine ⟨1 / N^r, Record ↥S W (Fin q) (s.steps q (Fintype.card ↥S)), inferInstance, ?_⟩
  exact ⟨_, Frame.scheduled_local_of_exception G h f d (Function.Embedding.subtype (· ∈ S))
    hdeg h0 hn (exceptions G S α a q) H s (max_le_iff.mp hq).1 (max_le_iff.mp hq).2
    (near_candidates G h S ζ) le_rfl ha (exceptions_cover G h S α a)
    le_rfl hE le_rfl hterm⟩

theorem endpoint_of_last_inputs {t η ζ : ℝ}
    (hη : 0 < η) (hη' : η ≤ coarse) (ht : 0 < t) (hta : t ≤ η/100)
    (hz : ζ ≤ 1/10)
    (hlast : ∀ α : ℝ, 0 < α → ∃ a : ℝ, 2000*a ≤ α ∧
      ∃ s : ScheduleParams a ζ, LastInputs.{u} s t η) : Statement.{u} :=
  endpoint_of_local (local_of_last_inputs hη hη' ht hta hz hlast)

end Endpoint
