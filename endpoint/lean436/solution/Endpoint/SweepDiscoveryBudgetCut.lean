import Endpoint.ExploreTreeUnionScale
import Endpoint.External.DiscoveryConstants

/-! # A logarithmic cutoff for simultaneous exploration and route sizes -/

open Endpoint.External.Discovery Endpoint.Explore Real
noncomputable section

namespace Endpoint.Sweep

/-- The exponent before taking the union over choices in the exploration.
One extra power allows a second exceptional set for the palette test. -/
def discoveryPower (K : Constants) (d : ℕ) := K.k0 + 6 + (d + 6 + 1)

def discoveryCut (K : Constants) (η : ℝ) (d n : ℕ) : ℕ :=
  ⌈cutoffCoeff (discoveryPower K d) (K.C2 η) * log ((n : ℝ)+1)⌉₊

def discoveryRate (K : Constants) (η : ℝ) (d : ℕ) : ℝ :=
  cutoffCoeff (discoveryPower K d) (K.C2 η) + 1 / log 2

theorem discoveryRate_pos (K : Constants) (η : ℝ) (d : ℕ) :
    0 < discoveryRate K η d :=
  add_pos (cutoffCoeff_pos _ _ (by unfold discoveryPower; omega))
    (one_div_pos.mpr (log_pos (by norm_num)))

theorem discoveryCut_bounds (K : Constants) (η : ℝ) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < discoveryCut K η d n ∧
    (discoveryCut K η d n : ℝ) ≤ discoveryRate K η d * log ((n : ℝ)+1) := by
  have hn' : 2 ≤ (n : ℝ)+1 := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hC := cutoffCoeff_pos (discoveryPower K d) (K.C2 η) (by unfold discoveryPower; omega)
  have h := mul_pos hC (h2.trans_le hlog)
  refine ⟨Nat.ceil_pos.mpr h, (Nat.ceil_lt_add_one h.le).le.trans ?_⟩
  rw [discoveryRate, add_mul, one_div, inv_mul_eq_div]
  exact add_le_add le_rfl ((one_le_div h2).mpr hlog)

private theorem route_bounds {a c q r x : ℝ} {L : ℕ} (ha : 0 < a)
    (hx' : 1 ≤ (1 / log 2) * x) (hL : (L : ℝ) ≤ r * x)
    (hq : (1024 * ((1 + |c|) * r + 2 * (1 / log 2)) / a) * x ≤ q) :
    256 * ((1+c) * L + 2) ≤ a*q ∧ 4 * ((3+129*c)*L + 2) ≤ a*q := by
  have h₁ : 1024 * ((1 + |c|) * L + 2) ≤ a*q := by
    rw [div_mul_eq_mul_div, div_le_iff₀' ha] at hq
    refine le_trans ?_ hq
    rw [mul_assoc, add_mul _ _ x, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hL (by positivity))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 2)))
      (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg (α := ℝ) L)
  have h₃ : 0 ≤ |c| * L := by positivity
  constructor <;> linarith only [h₁,h₂,h₃,Nat.cast_nonneg (α := ℝ) L]

/-- One threshold works for the palette lower bound and both versions of
the route's singleton budget. -/
theorem discovery_threshold (K : Constants) (η : ℝ) (d : ℕ) (ha : 0 < K.af) :
    ∃ M : ℕ, ∀ n q : ℕ, 0 < n → (M : ℝ) * log ((n : ℝ)+1) ≤ q →
      let L := discoveryCut K η d n
      10000 ≤ q ∧ 256 * ((1+K.C4)*L + 2) ≤ K.af*q ∧
      4 * ((3+129*K.C4)*L + 2) ≤ K.af*q := by
  obtain ⟨M,hM⟩ := exists_nat_ge (max (10000 / log 2)
    (1024 * ((1 + |K.C4|) * discoveryRate K η d + 2 * (1 / log 2)) / K.af))
  obtain ⟨hm,hm'⟩ := max_le_iff.mp hM
  refine ⟨M,?_⟩
  intro n q hn hq L
  have hn' : 2 ≤ (n : ℝ)+1 := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hx := (h2.trans_le hlog).le
  have hq' : 10000 ≤ (q : ℝ) := ((div_le_iff₀ h2).mp hm).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hq)
  refine ⟨by exact_mod_cast hq', route_bounds ha ?_ (discoveryCut_bounds K η d hn).2
    ((mul_le_mul_of_nonneg_right hm' hx).trans hq)⟩
  rw [one_div, inv_mul_eq_div]
  exact (one_le_div h2).mpr hlog

end Endpoint.Sweep
