import Endpoint.External.FineGeometry
import Endpoint.External.RouteProbabilitySetup

/-! # The donor-test inputs from a fine scale

At a fine scale `η ≤ 10⁻⁵` every island row has at most `η q ≤ q/10⁵`
exterior neighbours (`exterior_small`), and the islands have at most
`1.001 q` rows (`size_small`). Islands with at most `127` users each can be
ordered so that every island receives at most `127 e` incidences from users in
later islands (`incidence_order`, by averaging). With exterior degree `e` and
`10⁵ e ≤ q`, the forbidden events at one island have total probability at
most `1/16` (`sparse_sum`), which is the dependency condition of the donor
stage. These are the geometric inputs of `DonorInputs`.
-/

open Finset
open Finset

namespace Endpoint.External.RouteModel

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

open Endpoint.External.Fine

theorem exterior_small (F : Setting G q) (hη : F.η ≤ 1 / 100000) (i : Fin F.N) {y : W}
    (hy : y ∈ F.Y i) : 100000 * ((G.neighborFinset y).filter fun w => w ∉ F.Y i).card ≤ q := by
  have h := F.exterior i y hy
  unfold degIn at h
  have hset : (G.neighborFinset y).filter (fun w => w ∉ F.Y i) = G.neighborFinset y ∩ (F.Y i)ᶜ := by
    ext w; simp
  rw [hset]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h2 : (100000 : ℝ) * ((G.neighborFinset y ∩ (F.Y i)ᶜ).card : ℝ) ≤ q := by
    nlinarith [F.ηpos]
  exact_mod_cast h2

theorem size_small (F : Setting G q) (i : Fin F.N) : 1000 * (F.Y i).card ≤ 1001 * q := by
  exact (F.dense i).2.1

private theorem order_aux {α : Type*} [DecidableEq α] (c : α → α → ℕ) (B : ℕ)
    (hyp : ∀ R : Finset α, R.Nonempty → ∃ j ∈ R, ∑ i ∈ R.erase j, c i j ≤ B) :
    ∀ n (R : Finset α), R.card = n → ∃ f : Fin n → α, Function.Injective f ∧ (∀ k, f k ∈ R) ∧
      ∀ k, ∑ k' ∈ univ.filter (fun k' => k < k'), c (f k') (f k) ≤ B := by
  intro n
  induction n with
  | zero =>
    intro R _
    exact ⟨Fin.elim0, fun a => a.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ n ih =>
    intro R hR
    have hne : R.Nonempty := by
      rw [← Finset.card_pos, hR]; exact Nat.succ_pos n
    obtain ⟨j, hj, hjB⟩ := hyp R hne
    have hcard : (R.erase j).card = n := by
      rw [Finset.card_erase_of_mem hj, hR]; rfl
    obtain ⟨f', hinj, hmem, hsum⟩ := ih (R.erase j) hcard
    refine ⟨Fin.cons j f', ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hinj⟩
      rintro ⟨k, hk⟩
      have := hmem k
      rw [hk] at this
      simp at this
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hj
      · simpa using Finset.mem_of_mem_erase (hmem k)
    · intro k
      rw [Finset.sum_filter]
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.sum_univ_succ]
        simp only [lt_self_iff_false, if_false, zero_add, Fin.cons_zero, Fin.cons_succ,
          Fin.succ_pos, if_true]
        calc ∑ i : Fin n, c (f' i) j = ∑ x ∈ univ.image f', c x j := by
              rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          _ ≤ ∑ x ∈ R.erase j, c x j := by
              apply Finset.sum_le_sum_of_subset
              intro x hx
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
              exact hmem a
          _ ≤ B := hjB
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_lt_succ_iff, Fin.not_lt_zero, if_false,
          zero_add]
        have := hsum k
        rw [Finset.sum_filter] at this
        exact this

/-- Order islands so that each receives few incidences from users in later islands. -/
theorem incidence_order {m : ℕ} (Y U : Fin m → Finset W) (hUY : ∀ i, U i ⊆ Y i)
    (hU : ∀ i, (U i).card ≤ 127) {e : ℕ}
    (hext : ∀ i, ∀ u ∈ Y i, ((G.neighborFinset u).filter fun w => w ∉ Y i).card ≤ e)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) :
    ∃ σ : Fin m ≃ Fin m, ∀ k : Fin m,
      ∑ k' ∈ univ.filter (fun k' => k < k'), ∑ u ∈ U (σ k'),
        (G.neighborFinset u ∩ Y (σ k)).card ≤ 127 * e := by
  set c : Fin m → Fin m → ℕ := fun i j => ∑ u ∈ U i, (G.neighborFinset u ∩ Y j).card with hc
  -- each island sends at most `127 e` incidences to the other islands of any set
  have hsend : ∀ (R : Finset (Fin m)) (i : Fin m), i ∉ R → ∑ j ∈ R, c i j ≤ 127 * e := by
    intro R i hi
    simp only [hc]
    rw [Finset.sum_comm]
    calc ∑ u ∈ U i, ∑ j ∈ R, (G.neighborFinset u ∩ Y j).card
        ≤ ∑ u ∈ U i, e := by
          apply Finset.sum_le_sum
          intro u hu
          have hdj : (R : Set (Fin m)).PairwiseDisjoint fun j => G.neighborFinset u ∩ Y j := by
            intro a _ b _ hab
            exact Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right (hdisj a b hab))
          rw [← Finset.card_biUnion hdj]
          refine le_trans (Finset.card_le_card ?_) (hext i u (hUY i hu))
          intro w hw
          obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hw
          have hji : i ≠ j := fun h => hi (h ▸ hj)
          have hw' := Finset.mem_inter.mp hw
          refine Finset.mem_filter.mpr ⟨hw'.1, fun hwi => ?_⟩
          exact Finset.disjoint_left.mp (hdisj i j hji) hwi hw'.2
      _ = (U i).card * e := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 127 * e := Nat.mul_le_mul_right e (hU i)
  have hyp : ∀ R : Finset (Fin m), R.Nonempty → ∃ j ∈ R, ∑ i ∈ R.erase j, c i j ≤ 127 * e := by
    intro R hR
    apply Finset.exists_le_of_sum_le hR
    have hswap : ∑ j ∈ R, ∑ i ∈ R.erase j, c i j = ∑ i ∈ R, ∑ j ∈ R.erase i, c i j := by
      have h1 : ∀ j, ∑ i ∈ R.erase j, c i j = ∑ i ∈ R, if i ≠ j then c i j else 0 := by
        intro j
        rw [← Finset.sum_filter, Finset.filter_ne']
      have h2 : ∀ i, ∑ j ∈ R.erase i, c i j = ∑ j ∈ R, if i ≠ j then c i j else 0 := by
        intro i
        rw [← Finset.sum_filter, Finset.filter_ne]
      simp only [h1, h2]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_const, smul_eq_mul]
    calc ∑ i ∈ R, ∑ j ∈ R.erase i, c i j ≤ ∑ i ∈ R, 127 * e := by
          apply Finset.sum_le_sum
          intro i _
          exact hsend _ i (Finset.notMem_erase i R)
      _ = R.card * (127 * e) := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨f, hinj, -, hsum⟩ := order_aux c (127 * e) hyp m univ (by simp)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  refine ⟨Equiv.ofBijective f hbij, fun k => ?_⟩
  exact hsum k

/-- The local dependency sum of the donor events at one island. -/
theorem sparse_sum {n₁ n₂ e : ℕ} (hq : 0 < q) (h₁ : n₁ ≤ 127 * e) (h₂ : 1000 * n₂ ≤ 1001 * q * e)
    (he : 100000 * e ≤ q) :
    (n₁ : ℝ) * (16 / q) + n₂ * (1024 / (q : ℝ) ^ 2) ≤ 1 / 16 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁r : (n₁ : ℝ) ≤ 127 * e := by exact_mod_cast h₁
  have h₂r : (1000 : ℝ) * n₂ ≤ 1001 * q * e := by exact_mod_cast h₂
  have her : (100000 : ℝ) * e ≤ q := by exact_mod_cast he
  have hn₁ : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hrw : (n₁ : ℝ) * (16 / q) + n₂ * (1024 / (q : ℝ) ^ 2)
      = (16 * n₁ * q + 1024 * n₂) / (q : ℝ) ^ 2 := by
    field_simp
  rw [hrw, div_le_iff₀ hpos]
  nlinarith

end Endpoint.External.RouteModel
