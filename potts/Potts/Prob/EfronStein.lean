import Mathlib

/-! # Efron–Stein for independent Bernoulli coordinates

For independent coordinates `k ∈ K` that are on with probability `π k`,
the variance of any function of the set of coordinates that are on is at
most the sum over coordinates of the expected conditional variance of
that coordinate, `π k (1 - π k) (Φ (U ∪ {k}) - Φ U)²`, averaged over the
other coordinates.

The proof is by induction on `K`: conditioning on one coordinate `k`
splits the variance into the variance of the conditional mean
`Ψ U = (1 - π k) Φ U + π k Φ (U ∪ {k})` and the expected conditional
variance of `k`; the induction hypothesis applies to `Ψ`, and Jensen's
inequality bounds the one-coordinate increments of `Ψ` by those of `Φ`.
-/

open Finset

namespace Potts

noncomputable section

variable {κ : Type*} [DecidableEq κ]

/-- Product Bernoulli law of the set `U ⊆ K` of coordinates that are on. -/
def bern (π : κ → ℝ) (K U : Finset κ) : ℝ :=
  (∏ k ∈ U, π k) * ∏ k ∈ K \ U, (1 - π k)

/-- Conditioning on a fresh coordinate `k`: an expectation under the law on
`insert k K` is the expectation under the law on `K` of the conditional mean
over the coordinate `k`. -/
theorem sum_bern_insert (π : κ → ℝ) {k : κ} {K : Finset κ} (hk : k ∉ K)
    (g : Finset κ → ℝ) :
    ∑ U ∈ (insert k K).powerset, bern π (insert k K) U * g U =
      ∑ U ∈ K.powerset, bern π K U * ((1 - π k) * g U + π k * g (insert k U)) := by
  rw [sum_powerset_insert hk, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  have hkU : k ∉ U := fun h => hk (mem_powerset.mp hU h)
  have h1 : insert k K \ U = insert k (K \ U) := by
    ext j
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, hj⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hj⟩
    · rintro (h | ⟨h, hj⟩)
      · exact ⟨Or.inl h, h ▸ hkU⟩
      · exact ⟨Or.inr h, hj⟩
  have h2 : insert k K \ insert k U = K \ U := by
    ext j
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h | h, hjk, hj⟩
      · exact absurd h hjk
      · exact ⟨h, hj⟩
    · rintro ⟨h, hj⟩
      exact ⟨Or.inr h, fun e => hk (e ▸ h), hj⟩
  have hkKU : k ∉ K \ U := fun h => hk (mem_sdiff.mp h).1
  simp only [bern, h1, h2, prod_insert hkU, prod_insert hkKU]
  ring

theorem sum_bern (π : κ → ℝ) (K : Finset κ) : ∑ U ∈ K.powerset, bern π K U = 1 := by
  induction K using Finset.induction_on with
  | empty => simp [bern]
  | @insert k K hk ih =>
    have h := sum_bern_insert π hk (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp only [sub_add_cancel, mul_one, ih]

theorem bern_nonneg {π : κ → ℝ} (hπ : ∀ k, 0 ≤ π k ∧ π k ≤ 1) (K U : Finset κ) :
    0 ≤ bern π K U :=
  mul_nonneg (prod_nonneg fun k _ => (hπ k).1)
    (prod_nonneg fun k _ => sub_nonneg.mpr (hπ k).2)

/-- Jensen's inequality for a two-point average. -/
theorem sq_convex_comb {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (A B : ℝ) :
    ((1 - q) * A + q * B) ^ 2 ≤ (1 - q) * A ^ 2 + q * B ^ 2 := by
  have h : (1 - q) * A ^ 2 + q * B ^ 2 - ((1 - q) * A + q * B) ^ 2 =
      q * (1 - q) * (A - B) ^ 2 := by ring
  have : 0 ≤ q * (1 - q) * (A - B) ^ 2 :=
    mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (sq_nonneg _)
  linarith

theorem efron_stein (π : κ → ℝ) (hπ : ∀ k, 0 ≤ π k ∧ π k ≤ 1) (K : Finset κ)
    (Φ : Finset κ → ℝ) :
    ∑ U ∈ K.powerset, bern π K U * Φ U ^ 2 - (∑ U ∈ K.powerset, bern π K U * Φ U) ^ 2 ≤
      ∑ k ∈ K, π k * (1 - π k) *
        ∑ U ∈ (K.erase k).powerset, bern π (K.erase k) U * (Φ (insert k U) - Φ U) ^ 2 := by
  induction K using Finset.induction_on generalizing Φ with
  | empty => simp [bern]
  | @insert k K hk ih =>
    have hq : 0 ≤ π k ∧ π k ≤ 1 := hπ k
    -- The conditional mean over the coordinate `k`.
    have hIH := ih (fun U => (1 - π k) * Φ U + π k * Φ (insert k U))
    rw [sum_bern_insert π hk (fun U => Φ U ^ 2), sum_bern_insert π hk Φ]
    have split : ∀ U, bern π K U * ((1 - π k) * Φ U ^ 2 + π k * Φ (insert k U) ^ 2) =
        bern π K U * ((1 - π k) * Φ U + π k * Φ (insert k U)) ^ 2 +
          π k * (1 - π k) * (bern π K U * (Φ (insert k U) - Φ U) ^ 2) := by
      intro U; ring
    simp only [split, sum_add_distrib, ← mul_sum]
    rw [sum_insert hk, erase_insert hk]
    -- Jensen on the increments of the conditional mean.
    have hterm : ∀ j ∈ K, π j * (1 - π j) *
        ∑ U ∈ (K.erase j).powerset, bern π (K.erase j) U *
          ((1 - π k) * Φ (insert j U) + π k * Φ (insert k (insert j U)) -
            ((1 - π k) * Φ U + π k * Φ (insert k U))) ^ 2 ≤
        π j * (1 - π j) *
        ∑ U ∈ ((insert k K).erase j).powerset,
          bern π ((insert k K).erase j) U * (Φ (insert j U) - Φ U) ^ 2 := by
      intro j hj
      have hkj : k ≠ j := fun e => hk (e ▸ hj)
      have hkK' : k ∉ K.erase j := fun h => hk (mem_of_mem_erase h)
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hπ j).1 (sub_nonneg.mpr (hπ j).2))
      rw [erase_insert_of_ne hkj, sum_bern_insert π hkK']
      refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (bern_nonneg hπ _ _)
      have hcomm : insert k (insert j U) = insert j (insert k U) := insert_comm k j U
      have heq : (1 - π k) * Φ (insert j U) + π k * Φ (insert k (insert j U)) -
            ((1 - π k) * Φ U + π k * Φ (insert k U)) =
          (1 - π k) * (Φ (insert j U) - Φ U) +
            π k * (Φ (insert j (insert k U)) - Φ (insert k U)) := by
        rw [hcomm]; ring
      rw [heq]
      exact sq_convex_comb hq _ _
    have hsum := sum_le_sum hterm
    linarith
end

end Potts
