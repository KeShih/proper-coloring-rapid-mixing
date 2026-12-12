import Endpoint.PaletteWeightsGraphRow
import Endpoint.PaletteWeightsCore

/-! # The graph boundary operator has contraction factor at most 244 κ η -/

open Finset

namespace Endpoint.PaletteFloor

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V) (S : Finset V)
    {q κ η t d : ℝ} {b b' : V → ℝ} {u u' : I → ℝ}

omit [Fintype I] in
theorem width_nonneg (hq : 0 < q) (i : I) : 0 ≤ width G Y q i :=
  div_nonneg (Nat.cast_nonneg _) hq.le

omit [Fintype I] in
theorem rowSets_bound {i : I} (hi : 1 ≤ κ * width G Y q i)
    {F : Finset V} (hF : F ∈ rowSets G Y q κ i) :
    (F.card : ℝ) ≤ 61 * κ * width G Y q i := by
  have hm : (F.card : ℝ) ≤ ⌈60 * κ * width G Y q i⌉₊ := by
    exact_mod_cast (mem_filter.mp hF).2
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 60 * κ * width G Y q i by linarith)
  linarith

theorem aggregate_nonneg (hq : 0 < q) (κ : ℝ) (b : V → ℝ) (u : I → ℝ)
    (i : I) : 0 ≤ aggregate G Y S q κ b u i := by
  unfold aggregate
  split
  · apply mul_nonneg (div_nonneg (by norm_num) (width_nonneg G Y hq i))
    have hem : ∅ ∈ rowSets G Y q κ i := by simp [rowSets]
    simpa only [sum_empty] using
      le_sup' (fun F : Finset V => ∑ l ∈ F, incoming G Y S q b u i l) hem
  · exact le_rfl

theorem aggregate_affine (hq : 0 < q) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (hdeg : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * q)
    (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hb : ∀ v, b v ≤ t * b' v + d) (hu : ∀ i, u i ≤ t * u' i + d) (i : I) :
    aggregate G Y S q κ b u i ≤ t * aggregate G Y S q κ b' u' i + (244 * κ * η) * d := by
  unfold aggregate
  split
  case isFalse => rw [mul_zero, zero_add]; positivity
  case isTrue hi =>
    have hw : 0 < width G Y q i :=
      pos_of_mul_pos_right (zero_lt_one.trans_le hi) hκ.le
    let M := (rowSets G Y q κ i).sup' (rowSets_nonempty G Y q κ i)
      (fun F => ∑ l ∈ F, incoming G Y S q b' u' i l)
    have hs : (rowSets G Y q κ i).sup' (rowSets_nonempty G Y q κ i)
        (fun F => ∑ l ∈ F, incoming G Y S q b u i l) ≤
        t * M + 61 * κ * width G Y q i * (η * d) := by
      refine sup'_le _ _ fun F hF => ?_
      have hsub := mem_powerset.mp (mem_filter.mp hF).1
      refine (sum_le_sum (s := F) fun l hl =>
        incoming_affine G Y S hq hY hS hd hb hu i l (hdeg i l (hsub hl))).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (le_sup' (fun A => ∑ l ∈ A, incoming G Y S q b' u' i l) hF) ht)
        (mul_le_mul_of_nonneg_right (rowSets_bound G Y hi hF) (mul_nonneg hη hd))
    refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 / width G Y q i by positivity)).trans_eq ?_
    change _ = t * (4 / width G Y q i * M) + (244 * κ * η) * d
    field_simp
    ring

theorem aggregate_isAggregator (hq : 0 < q) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hc : 244 * κ * η ≤ 1 / 2)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (hdeg : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * q) :
    IsAggregator (aggregate G Y S q κ) (244 * κ * η) := by
  refine ⟨hc, aggregate_nonneg G Y S hq κ, ?_, ?_⟩
  · intro b u hb hu i
    simpa using aggregate_affine G Y S hq hκ hη hY hS hdeg
      (b := b) (b' := b) (u := u) (u' := u) (t := 0) (d := 1) le_rfl zero_le_one
      (by simpa) (by simpa) i
  · intro b b' u u' t d ht hd hb hu i
    refine (aggregate_affine G Y S hq hκ hη hY hS hdeg ht hd
      (fun v => (hb v).trans (le_add_of_nonneg_right hd)) hu i).trans ?_
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc hd).trans_eq (by ring))

end Endpoint.PaletteFloor
