import Endpoint.LinkMissing

/-! # Inserting the squared test in a conditional palette estimate

The variance term below measures the change of the test inside the
island with its exterior held fixed.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Link

private lemma two_squares {a b t M : ℝ} (ht : 0 ≤ t) (hM : t ≤ M) :
    a ^ 2 * t ≤ 2 * (b ^ 2 * t) + 2 * M * ((a - b) * (a - b)) := by
  have h := mul_le_mul_of_nonneg_right hM (mul_self_nonneg (a - b))
  linarith only [h, mul_nonneg (sq_nonneg (a - 2*b)) ht]

/-- A comparison in uniform conditional mass implies the corresponding
comparison under the squared test, at the cost of a conditional variance. -/
theorem square_transfer {X : Type*} (S : Finset X) (f g g' : X → ℝ) {K M : ℝ}
    (hK : 0 ≤ K)
    (hg : ∀ x ∈ S, 0 ≤ g x ∧ g x ≤ M) (hg' : ∀ x ∈ S, 0 ≤ g' x ∧ g' x ≤ M)
    (hcomp : finE S g ≤ K * finE S g') :
    finE S (fun x => f x ^ 2 * g x) ≤
      4*K * finE S (fun x => f x ^ 2 * g' x) + (2 + 4*K)*M * finVar S f := by
  let b := finE S f
  let d := fun x => (f x - b) * (f x - b)
  have hd : finE S d = finVar S f := rfl
  have hleft : finE S (fun x => f x ^ 2 * g x) ≤
      finE S (fun x => 2 * (b ^ 2 * g x) + 2*M * d x) :=
    finE_mono _ fun x hx => two_squares (hg x hx).1 (hg x hx).2
  have hright : finE S (fun x => b ^ 2 * g' x) ≤
      finE S (fun x => 2 * (f x ^ 2 * g' x) + 2*M * d x) := by
    apply finE_mono
    intro x hx
    have h := two_squares (a := b) (b := f x) (hg' x hx).1 (hg' x hx).2
    dsimp only [d]
    rw [show b - f x = -(f x - b) by ring, neg_mul_neg] at h
    exact h
  rw [finE_add, finE_smul, finE_smul, finE_smul, hd] at hleft
  rw [finE_smul, finE_add, finE_smul, finE_smul, hd] at hright
  linarith only [hleft, mul_le_mul_of_nonneg_left hcomp (sq_nonneg b),
    mul_le_mul_of_nonneg_left hright hK]

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- The missing-edge count is the sum of the internal nondegrees. -/
theorem orderedMissing_eq :
    orderedMissing G = ∑ v, (Fintype.card V - 1 - G.degree v) := by
  unfold orderedMissing
  apply sum_congr rfl
  intro v _
  have hm : missing G v = (univ.erase v) \ G.neighborFinset v := by
    ext w
    simp [missing, ne_comm]
  have hs : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    have hn := (G.mem_neighborFinset v w).mp hw
    exact mem_erase.mpr ⟨(G.ne_of_adj hn).symm, mem_univ _⟩
  rw [hm, card_sdiff_of_subset hs, card_erase_of_mem (mem_univ v),
    card_univ, G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
theorem totalPalette_bound (P : Finset C) (hPL : ∀ v, L v ⊆ P) (x : V → C) :
    totalPalette G L x ≤ Fintype.card V * P.card := by
  calc
    _ ≤ ∑ _v : V, P.card := by
      apply sum_le_sum
      intro v _
      exact card_le_card ((filter_subset _ _).trans (hPL v))
    _ = _ := by simp

theorem orderedMissing_bound :
    orderedMissing G ≤ Fintype.card V * Fintype.card V := by
  calc
    _ ≤ ∑ _v : V, Fintype.card V := sum_le_sum fun v _ => card_le_univ (missing G v)
    _ = _ := by simp

omit [DecidableEq V] in
/-- The size and nondegree assumptions for islands with tolerance at most
one percent suffice for both incidence bounds used above. -/
theorem island_conditions (P : Finset C) (hq : 100 ≤ P.card)
    (hsize : 98 * P.card ≤ 100 * Fintype.card V)
    (hD : ∀ v, 100 * (Fintype.card V - 1 - G.degree v) ≤ 2 * P.card)
    (hPL : ∀ v, L v ⊆ P) (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    (∀ v, 8 * (P \ L v).card ≤ Fintype.card V) ∧
      (∀ v, 3 * Fintype.card V ≤ 4 * G.degree v) := by
  constructor
  · intro v
    have := hD v
    have := hL v
    have := card_sdiff_add_card_eq_card (hPL v)
    omega
  · intro v
    have := hD v
    omega

/-- The weighted missing-edge estimate with a squared test, derived from
the geometric and list assumptions on the island after exterior pinning. -/
theorem island_missing_test (P : Finset C) (hq : 100 ≤ P.card)
    (hsize : 98 * P.card ≤ 100 * Fintype.card V)
    (hupper : 100 * Fintype.card V ≤ 102 * P.card)
    (hD : ∀ v, 100 * (Fintype.card V - 1 - G.degree v) ≤ 2 * P.card)
    (hPL : ∀ v, L v ⊆ P) (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    {m : (V → C) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b) (f : (V → C) → ℝ) :
    finE (Ω G L) (fun x => f x ^ 2 * (m x * ((orderedMissing G : ℝ) / P.card))) ≤
      4*(40 + 4*R) * finE (Ω G L) (fun x =>
        f x ^ 2 * (m x * ((totalPalette G L x : ℝ) / P.card))) +
      (2 + 4*(40 + 4*R)) * (4 * P.card) * finVar (Ω G L) f := by
  have hc := island_conditions G L P hq hsize hD hPL hL
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : Fintype.card V ≤ 2 * P.card := by omega
  have hp : (0 : ℝ) < P.card := Nat.cast_pos.mpr (by omega)
  have bound (x : V → C) (hx : x ∈ Ω G L) (k : ℕ) (hk : k ≤ 4 * P.card * P.card) :
      0 ≤ m x * ((k : ℝ) / P.card) ∧ m x * ((k : ℝ) / P.card) ≤ 4 * P.card := by
    have hnonneg : 0 ≤ (k : ℝ) / P.card := by positivity
    refine ⟨mul_nonneg (hm x hx).1 hnonneg, ?_⟩
    apply (mul_le_of_le_one_left hnonneg (hm x hx).2).trans
    exact (div_le_iff₀ hp).mpr (by exact_mod_cast hk)
  apply square_transfer (M := 4 * P.card) _ _ _ _ (by positivity)
  · intro x hx
    apply bound x hx
    calc
      _ ≤ Fintype.card V * Fintype.card V := orderedMissing_bound G
      _ ≤ 2 * P.card * (2 * P.card) := Nat.mul_le_mul hn hn
      _ = _ := by ring
  · intro x hx
    apply bound x hx
    exact (totalPalette_bound G L P hPL x).trans (Nat.mul_le_mul_right _ (by omega))
  · exact weighted_missing G L P hc.1 hPL hc.2 (fun v => (Nat.le_add_right _ 2).trans (hL v))
      hR (fun x hx => (hm x hx).1) htilt

end Endpoint.Link
