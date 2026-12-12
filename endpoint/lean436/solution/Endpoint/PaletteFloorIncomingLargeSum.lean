import Endpoint.PaletteFloorIncomingLargeSumCore
import Endpoint.PaletteFloorIncomingCollision

/-! # Summing the two-site redraw bound over all parents -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Inbound
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {Y : I → Finset V} {S : Finset V} {κ r k : ℝ} {c : ℕ}

local notation "m" => (rate G q Y S κ r)
local notation "L" => (unifList q)
local notation "X" => (Ω G L)
local notation "T" => (largeContacts G q Y κ c k)

theorem large_sum (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hdeg : ∀ i, G.degree i + 2 ≤ q) (hq : 0 < q) (hκ : 0 < κ) (hk : 100 ≤ k)
    (hm : ∀ v, ∀ x ∈ X, 0 ≤ m v x ∧ m v x ≤ 1)
    (hs : ∀ v, ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i => x i ≠ y i).card ≤ 2 →
      m v x ≤ Real.exp 6 * m v y)
    (f : (V → ℕ) → ℝ) :
    ∑ v, meanSquare G q f (fun x => m v x * (T x v).card) ≤
      (32 * (1 + largeJ κ c k) + 4 * Real.exp 6) *
        (q * meanSquare G q f (weightedCount G q Y S κ r)) +
      24 * q * (q * finInner X f (Lop G L f)) := by
  have hv (v : V) := Collision.estimate G q v f (m v) (fun x => T x v)
    hdeg (hm v) (hs v) (fun x _ => largeContacts_subset G q Y κ c k x v)
    (largeJ_nonneg hκ c hk) (fun _ _ _ hl => largeContacts_overlap hl)
    (fun _ hx _ hl => largeContacts_degree hκ hk hY hdeg hx hl)
  have h := sum_le_sum (s := univ) (fun v _ => hv v)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, rate_sum hq] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (neighborhood_energy hdeg f) (by positivity)))

end
end Endpoint.PaletteFloor.Inbound
