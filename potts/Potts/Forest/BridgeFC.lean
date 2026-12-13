import Potts.Forest.BridgeSum

/-! # Bridge to the endpoint Walsh modes, III: the two sides of (FC)

With live set `univ` and an arbitrary pinning `σ₀`:

* the synthesized slow current of the endpoint theorem at a state `x` is
  `gen H L w f x` (`total_eq`);
* its spare-weighted cost, with winners chosen by `Wins`, is
  `Σ_i spare_i · J_i` (`cost_eq`). Here each mode has counting coefficient
  `√N · hat`, and the factor `N` is recovered by summing the per-state
  squared current over the `N` states of its cube, via `Σ_x rows_k(x)² = 1`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace CubeCalc

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

section Charge

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

/-- Squared current of the mode `S` of the `(a,b)` cube through `y`, weighted
by the total `u`-weight of its lightest trees. -/
def modeCharge (w u : V → ℝ) (f : (V → ℕ) → ℝ) (y : V → ℕ) (a b : ℕ)
    (S : Finset (Finset V)) : ℝ :=
  (∑ D ∈ S, if Wins w S D then ∑ i ∈ D, u i else 0) * (hat H L f y a b S / mmin w S) ^ 2

end Charge

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ} {σ₀ : V → ℕ}

theorem hat_comm (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (S : Finset (Finset V)) :
    hat H L f x a b S = hat H L f x b a S := by
  unfold hat
  have hf : flip x a b = flip x b a := funext (flip_comm x a b)
  rw [trees_comm x a b, hf]

theorem modeCharge_empty (w u : V → ℝ) (f : (V → ℕ) → ℝ) (y : V → ℕ) (a b : ℕ) :
    modeCharge H L w u f y a b ∅ = 0 := by
  simp [modeCharge]

theorem modeCharge_comm (w u : V → ℝ) (f : (V → ℕ) → ℝ) (y : V → ℕ) (a b : ℕ)
    (S : Finset (Finset V)) :
    modeCharge H L w u f y a b S = modeCharge H L w u f y b a S := by
  unfold modeCharge
  rw [hat_comm]

/-- With live set `univ` the residual spare is the list spare. -/
theorem pinningSpare_eq (σ₀ : V → ℕ) (i : V) :
    Endpoint.Pinning.spare H L univ σ₀ i = spare H L i := by
  unfold Endpoint.Pinning.spare Endpoint.Pinning.residual Endpoint.Pinning.liveDeg spare
  have he : H.neighborFinset i \ univ = ∅ := by simp
  rw [he, image_empty, sdiff_empty, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- The `u`-weighted current at one state, mode by mode. -/
theorem sum_weight_mul_cur (w u : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    ∑ i, u i * cur H L w f i x =
      ∑ p ∈ pairs L, ∑ S ∈ (trees H L x p.1 p.2).powerset, modeCharge H L w u f x p.1 p.2 S := by
  simp only [cur, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun p _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun S _ => ?_)
  refine sum_comm.trans ?_
  unfold modeCharge
  rw [sum_mul]
  refine sum_congr rfl fun D _ => ?_
  have e : ∀ i, u i * (if Wins w S D ∧ i ∈ D then
      hat H L f x p.1 p.2 S ^ 2 / mass w D ^ 2 else 0) =
      if i ∈ D then (if Wins w S D then u i * (hat H L f x p.1 p.2 S ^ 2 / mass w D ^ 2)
        else 0) else 0 := by
    intro i
    by_cases hW : Wins w S D <;> by_cases hi : i ∈ D <;> simp [hW, hi]
  rw [sum_congr rfl fun i _ => e i, sum_ite_mem, univ_inter]
  split_ifs with hW
  · rw [← sum_mul, mmin_eq_of_wins hW, div_pow]
  · simp

/-- The endpoint synthesized slow current is the forest generator. -/
theorem total_eq (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : ↥(Endpoint.Pinning.pinned H L univ σ₀)) :
    Endpoint.Forest.total (Endpoint.Walsh.rows (cubes H L σ₀))
        (Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
          (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val)) x =
      gen H L w f x.val := by
  have hx : x.val ∈ Ω H L := by
    rw [← pinned_univ (σ₀ := σ₀)]
    exact x.property
  unfold Endpoint.Forest.total
  simp only [rows_mul_slow]
  rw [sum_modes (σ₀ := σ₀) hx (fun a b S => hat H L f x.val a b S / mmin w S)
    (fun a b => by simp [mmin_empty]) (fun a b S => by rw [hat_comm])]
  rfl

/-- The spare-weighted cost of the endpoint theorem is `Σ_i spare_i J_i`. -/
theorem cost_eq {w : V → ℝ} (hg : Endpoint.Palette.Generic w) (f : (V → ℕ) → ℝ)
    (c : Endpoint.Walsh.Mode (cubes H L σ₀) → Finset V)
    (hc : Endpoint.Forest.Wins (Endpoint.Walsh.trees (cubes H L σ₀))
      (fun d => ∑ i ∈ d, w i) c) :
    Endpoint.Forest.cost (fun k => ∑ i ∈ c k, Endpoint.Pinning.spare H L univ σ₀ i)
        (Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
          (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val)) =
      ∑ i, spare H L i * J H L w f i := by
  have hwin : ∀ k : Endpoint.Walsh.Mode (cubes H L σ₀),
      ∑ i ∈ c k, Endpoint.Pinning.spare H L univ σ₀ i =
        ∑ D ∈ toSet k.2.val, if Wins w (toSet k.2.val) D then ∑ i ∈ D, spare H L i else 0 := by
    intro k
    have hk : Wins w (toSet k.2.val) (c k) := hc k
    rw [sum_eq_single_of_mem (c k) hk.1, if_pos hk]
    · exact sum_congr rfl fun i _ => pinningSpare_eq σ₀ i
    · intro D _ hD
      rw [if_neg]
      intro hW
      exact hD (wins_unique hg hW hk)
  have step : ∀ (k : Endpoint.Walsh.Mode (cubes H L σ₀))
      (x : ↥(Endpoint.Pinning.pinned H L univ σ₀)),
      (∑ i ∈ c k, Endpoint.Pinning.spare H L univ σ₀ i) *
        (Endpoint.Walsh.rows (cubes H L σ₀) k x *
          Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
            (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val) k) ^ 2 =
      if k.1.val.1 = Endpoint.Pinning.Cube.base H L univ x.val k.1.val.2.1 k.1.val.2.2 then
        modeCharge H L w (spare H L) f x.val k.1.val.2.1 k.1.val.2.2 (toSet k.2.val) else 0 := by
    intro k x
    rw [rows_mul_slow, hwin k]
    split_ifs
    · rfl
    · simp
  have hsq : ∀ k : Endpoint.Walsh.Mode (cubes H L σ₀),
      Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
          (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val) k ^ 2 =
        ∑ x, (Endpoint.Walsh.rows (cubes H L σ₀) k x *
          Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
            (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val) k) ^ 2 := by
    intro k
    simp only [mul_pow]
    rw [← sum_mul, sum_rows_sq, one_mul]
  have hJ : ∑ i, spare H L i * J H L w f i =
      ∑ x ∈ Ω H L, ∑ i, spare H L i * cur H L w f i x := by
    simp only [J, mul_sum]
    exact sum_comm
  unfold Endpoint.Forest.cost
  simp only [hsq, mul_sum]
  rw [sum_comm, hJ, ← pinned_univ (σ₀ := σ₀),
    ← sum_coe_sort (Endpoint.Pinning.pinned H L univ σ₀)]
  refine sum_congr rfl fun (x : ↥(Endpoint.Pinning.pinned H L univ σ₀)) _ => ?_
  have hx : x.val ∈ Ω H L := by
    rw [← pinned_univ (σ₀ := σ₀)]
    exact x.property
  rw [sum_congr rfl fun k _ => step k x, sum_weight_mul_cur,
    sum_modes (σ₀ := σ₀) hx (modeCharge H L w (spare H L) f x.val)
      (fun a b => modeCharge_empty w _ f x.val a b) (fun a b S => modeCharge_comm w _ f x.val a b S)]

end

end CubeCalc

end Potts
