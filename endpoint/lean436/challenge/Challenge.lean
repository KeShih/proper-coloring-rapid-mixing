import Chain

open ColoringFiveQuarters

namespace Endpoint

universe u

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

def distance (t : ℕ) (x : V → ℕ) : ℝ :=
  tvDist (Ω G (unifList q))
    (fun y => markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t x y)

def guarantee (B : ℝ) : Prop :=
  IsRevPSDChain (Ω G (unifList q)) (heatBathKernel G (unifList q)) ∧
  HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q)) (1 / B) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ x ∈ Ω G (unifList q), ∀ t : ℕ,
    B * (1 + Real.log (1 / ε)) ≤ (t : ℝ) → distance G q t x ≤ ε

/-- One polynomial works for every nonempty graph, palette, proper start and accuracy. -/
def Statement : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ),
      (∀ v, F.degree v + 2 ≤ k) →
      guarantee F k (((Fintype.card W : ℝ) + 1) ^ C)

variable (hq : G.maxDegree + 2 ≤ q)

def worstDistance (hq : G.maxDegree + 2 ≤ q) (t : ℕ) : ℝ :=
  (Ω G (unifList q)).sup' (Ω_nonempty (fun v => by
    rw [unifList, Finset.card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree v) 2).trans hq)) (distance G q t)

def mixingTime (ε : ℝ) (hex : ∃ t, worstDistance G q hq t ≤ ε) : ℕ :=
  Nat.find hex

/-- The same uniform threshold with the least worst-start mixing time. -/
def TheoremA : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ) (hk : F.maxDegree + 2 ≤ k),
      let B := ((Fintype.card W : ℝ) + 1) ^ C
      IsRevPSDChain (Ω F (unifList k)) (heatBathKernel F (unifList k)) ∧
      HasChainGap (Ω F (unifList k)) (heatBathKernel F (unifList k)) (1 / B) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ hex : ∃ t, worstDistance F k hk t ≤ ε,
          IsLeast {t | worstDistance F k hk t ≤ ε} (mixingTime F k hk ε hex) ∧
          (mixingTime F k hk ε hex : ℝ) ≤ 2 * B * (1 + Real.log (1 / ε)) ∧
          (mixingTime F k hk ε hex : ℝ) ≤ C * B * (1 + Real.log (1 / ε))

end

theorem polynomial_mixing : Statement.{u} := by sorry

theorem theoremA : TheoremA.{u} := by sorry

end Endpoint
