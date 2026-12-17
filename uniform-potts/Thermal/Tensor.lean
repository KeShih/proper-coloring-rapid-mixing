import Thermal.Parameters
import Thermal.Projection
import Thermal.Small

/-! A uniform tensorization constant at positive temperature. -/
open Finset
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {B : ℝ}

lemma AT_mono {μ : Mass (V → ℕ)} {a b : ℝ} (h : AT μ q a) (hl : a ≤ b) : AT μ q b := by
  intro f hf
  refine (h f hf).trans (mul_le_mul_of_nonneg_right hl (sum_nonneg fun i _ => ?_))
  let x := fun _ : V => (0:ℕ)
  have hu := pin_univ x q
  rw [← hu]
  exact site_nonneg μ (mem_univ _) (by rw [hu]; exact hf)

theorem positive_tensorization {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) (hB : 0 < B),
      Allowed ε G.maxDegree q B → AT (law G hB) q A := by
  obtain ⟨b,hb,hb1,hmargin⟩ := margin he
  let κ := rate ε b
  have hk : 0 < κ := rate_pos he hb
  have hk1 : κ < 1 := rate_one he hb
  let c := κ^2/32
  have hc : 0 < c := by unfold c; positivity
  let L := (32/c)^2
  obtain ⟨m,hm⟩ := exists_nat_ge (2/c + 1)
  have hm1 : 1 ≤ m := by
    exact_mod_cast (show (1:ℝ) ≤ m by linarith [show 0 < 2/c by positivity])
  have hm2 : 2 ≤ c*((m:ℝ)-1) := by
    rw [mul_comm, ← div_le_iff₀ hc]
    linarith
  let r := ε/(1+ε)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_ge (max (L/(b*ε)) (L/(b*r)))
  let A := smallCost b Q m
  let C := max (fastCost κ) (A * 2^((Q+1)^m))
  refine ⟨C,le_trans ?_ (le_max_left _ _),?_⟩
  · exact Real.one_le_exp_iff.mpr (by positivity)
  intro V _ _ G _ q B hB h
  have hc' := hmargin _ _ _ h
  have hq : 0 < q := lt_of_lt_of_le (by decide) h.1
  obtain ⟨hscale,hmax⟩ := scale_bounds he hb hb1 h hB hc'
  rcases le_or_gt L (massScale ε b G.maxDegree q) with hl|hs
  · exact AT_mono (high_scale hk hk1 hq (G := G) hscale hmax hl) (le_max_left _ _)
  have hD : (G.maxDegree:ℝ) ≤ L/(b*ε) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_max_left _ _).trans hs.le
  have hq' : (q:ℝ) ≤ L/(b*r) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_max_right _ _).trans hs.le
  have hΔ : G.maxDegree ≤ Q := by exact_mod_cast hD.trans ((le_max_left _ _).trans hQ)
  have hqQ : q ≤ Q := by exact_mod_cast hq'.trans ((le_max_right _ _).trans hQ)
  have hbase := fun (s : Finset V) (σ : V → ℕ) (hσ : σ ∈ space V q) (hs : s.card ≤ m) =>
    small_AT hB h.2.2.1 hb hb1 hq hqQ hΔ hc' hσ hs
  exact AT_mono (bounded_scale hk hk1 hq hscale hmax hm1 hm2 hΔ (smallCost_nn hb Q m) hbase)
    (le_max_right _ _)

end Thermal
#print axioms Thermal.positive_tensorization
