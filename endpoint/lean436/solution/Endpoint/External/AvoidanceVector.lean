import Endpoint.External.AvoidanceLLL
import Endpoint.External.DonorJoint

/-! # The donor vector, `route:vector`

The donor vector is drawn from the product of the conditional laws given the
four tests, conditioned on avoiding the two kinds of forbidden events between
islands. Every prescribed vector has conditional probability at most
`exp(4 β) (8 / M₀)^{m'}`, where `β ≥ ∑ P(E_k) = O(m)`; this is `route:vector`
since `8^{m'} ≤ e^{3 m'}`. Events of the two kinds have probabilities at
most `16 / q` and `(32 / q)^2`, and per-island sums of `1/16` give the
sparsity hypothesis.
-/

open Finset

namespace Endpoint.External.Avoidance

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Fintype κ] [DecidableEq κ]

omit [DecidableEq α] in
private lemma prob_mono' (S : ι → Finset α) {A B : (ι → α) → Prop} [DecidablePred A]
    [DecidablePred B] (h : ∀ ω, A ω → B ω) : prob S A ≤ prob S B := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun ω hω => by
    rw [mem_filter] at hω ⊢
    exact ⟨hω.1, h ω hω.2⟩)

omit [Fintype ι] [DecidableEq κ] in
private lemma sum_cover_le (scope : κ → Finset ι) (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (t : Finset ι) (p : κ → Prop) [DecidablePred p] (hp : ∀ k, p k → ∃ i ∈ t, i ∈ scope k) :
    ∑ k ∈ univ.filter p, f k ≤ ∑ i ∈ t, ∑ k ∈ univ.filter (fun k => i ∈ scope k), f k := by
  rw [sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  have hnn : ∀ j ∈ t, 0 ≤ (if j ∈ scope k then f k else 0) := fun j _ => by
    split_ifs
    · exact hf k
    · exact le_refl 0
  split_ifs with h
  · obtain ⟨i, hi, hik⟩ := hp k h
    have := single_le_sum hnn hi
    simpa [hik] using this
  · exact sum_nonneg hnn

/-- Equation `route:vector`. -/
theorem route_vector {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (h : Local S E scope) {M₀ : ℝ} (hM : 0 < M₀)
    (hS : ∀ i, M₀ ≤ 8 * (S i).card) {β : ℝ} (hβ : ∑ k, prob S (E k) ≤ β) (v : ι → α) :
    prob S (fun ω => ω = v ∧ avoid E univ ω) / prob S (avoid E univ) ≤
      Real.exp (4 * β) * (8 / M₀) ^ Fintype.card ι := by
  have hne := h.nonempty
  have hA := avoid_all_exp h
  have hApos : 0 < prob S (avoid E univ) := avoid_pos h univ
  have h1 : prob S (fun ω => ω = v ∧ avoid E univ ω) ≤ (8 / M₀) ^ Fintype.card ι := by
    calc _ ≤ prob S (fun ω => ω = v) := prob_mono' S (fun ω h => h.1)
      _ ≤ ∏ i, (1 / ((S i).card : ℝ)) := prob_point S hne v
      _ ≤ ∏ _i : ι, (8 / M₀) := by
        apply prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        have hc : (0:ℝ) < (S i).card := by exact_mod_cast (hne i).card_pos
        rw [div_le_div_iff₀ hc hM]
        linarith [hS i]
      _ = _ := by rw [prod_const, card_univ]
  have h2 : Real.exp (-4 * β) ≤ prob S (avoid E univ) := by
    refine le_trans ?_ hA
    apply Real.exp_le_exp.mpr
    linarith
  rw [div_le_iff₀ hApos]
  calc _ ≤ (8 / M₀) ^ Fintype.card ι := h1
    _ = Real.exp (4 * β) * (8 / M₀) ^ Fintype.card ι * Real.exp (-4 * β) := by
        rw [mul_comm _ (Real.exp (-4 * β)), ← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left h2
        positivity

omit [DecidableEq κ] [DecidableEq α] in
/-- Sparsity from per-coordinate sums, for events on at most two coordinates. -/
theorem local_of_sums {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (hne : ∀ i, (S i).Nonempty) (hscope : ∀ k, (scope k).Nonempty)
    (hdep : ∀ k, DependsOn (E k) (scope k)) (hcard : ∀ k, (scope k).card ≤ 2)
    (hsum : ∀ i, ∑ k ∈ univ.filter (fun k => i ∈ scope k), prob S (E k) ≤ 1 / 16) :
    Local S E scope := by
  refine ⟨hne, hscope, hdep, fun k => ?_⟩
  calc ∑ k' ∈ univ.filter (fun k' => ¬ Disjoint (scope k') (scope k)), prob S (E k')
      ≤ ∑ i ∈ scope k, ∑ k' ∈ univ.filter (fun k' => i ∈ scope k'), prob S (E k') := by
        apply sum_cover_le scope _ (fun k' => prob_nonneg S _) (scope k)
        intro k' hk'
        obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp hk'
        exact ⟨i, hi2, hi1⟩
    _ ≤ ∑ _i ∈ scope k, (1 / 16 : ℝ) := sum_le_sum (fun i _ => hsum i)
    _ = (scope k).card * (1 / 16) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 / 16) := by
        gcongr
        exact_mod_cast hcard k
    _ = 1 / 8 := by norm_num

omit [DecidableEq κ] [DecidableEq α] in
/-- The total probability of the events is at most `|ι| / 16`. -/
theorem total_of_sums {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} (hscope : ∀ k, (scope k).Nonempty)
    (hsum : ∀ i, ∑ k ∈ univ.filter (fun k => i ∈ scope k), prob S (E k) ≤ 1 / 16) :
    ∑ k, prob S (E k) ≤ Fintype.card ι / 16 := by
  calc ∑ k, prob S (E k) = ∑ k ∈ univ.filter (fun _ => True), prob S (E k) := by
        rw [filter_true]
    _ ≤ ∑ i, ∑ k ∈ univ.filter (fun k => i ∈ scope k), prob S (E k) := by
        apply sum_cover_le scope _ (fun k' => prob_nonneg S _) univ
        intro k _
        obtain ⟨i, hi⟩ := hscope k
        exact ⟨i, mem_univ i, hi⟩
    _ ≤ ∑ _i : ι, (1 / 16 : ℝ) := sum_le_sum (fun i _ => hsum i)
    _ = Fintype.card ι / 16 := by
        rw [sum_const, nsmul_eq_mul, card_univ]
        ring

/-- An event of the first kind: the designated donors at the two ends of an
edge between users of the pair agree. -/
theorem first_kind_le (S : ι → Finset (ℕ × ℕ)) (hne : ∀ i, (S i).Nonempty) {i j : ι}
    (hij : i ≠ j) {q : ℕ} (hq : 0 < q) (a cu cw : ℕ)
    (hS : ∀ c, q * ((S j).filter fun e => Donor.designated a e cw = c).card ≤ 16 * (S j).card) :
    prob S (fun ω => Donor.designated a (ω i) cu = Donor.designated a (ω j) cw) ≤ 16 / q := by
  refine prob_agree_le S hne hij (fun x => Donor.designated a x cu)
    (fun x => Donor.designated a x cw) (β := 16 / q) ?_
  intro c
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := hS c
  rw [div_mul_eq_mul_div, le_div_iff₀ hq']
  have h' : ((q * ((S j).filter fun e => Donor.designated a e cw = c).card : ℕ) : ℝ) ≤
      ((16 * (S j).card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

private lemma ratio_le {q n m : ℕ} (hq : 0 < q) (hm : 0 < m) (h : q * n ≤ 32 * m) :
    (n : ℝ) / m ≤ 32 / q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ hm' hq']
  have h' : ((q * n : ℕ) : ℝ) ≤ ((32 * m : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- An event of the second kind: each island chooses its endpoint's colour as
a donor. -/
theorem second_kind_le (S : ι → Finset (ℕ × ℕ)) (hne : ∀ i, (S i).Nonempty) {i j : ι}
    (hij : i ≠ j) {q : ℕ} (hq : 0 < q) (cu cw : ℕ)
    (hSi : q * ((S i).filter fun e => e.1 = cu ∨ e.2 = cu).card ≤ 32 * (S i).card)
    (hSj : q * ((S j).filter fun e => e.1 = cw ∨ e.2 = cw).card ≤ 32 * (S j).card) :
    prob S (fun ω => ((ω i).1 = cu ∨ (ω i).2 = cu) ∧ ((ω j).1 = cw ∨ (ω j).2 = cw)) ≤
      1024 / (q : ℝ) ^ 2 := by
  refine (le_of_eq (prob_pair S hne hij (fun x : ℕ × ℕ => x.1 = cu ∨ x.2 = cu)
    (fun x : ℕ × ℕ => x.1 = cw ∨ x.2 = cw))).trans ?_
  have h1 := ratio_le hq (hne i).card_pos hSi
  have h2 := ratio_le hq (hne j).card_pos hSj
  calc _ ≤ (32 / (q : ℝ)) * (32 / q) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 1024 / (q : ℝ) ^ 2 := by ring

omit [DecidableEq α] [DecidableEq κ] in
/-- Per-island sums from the edge counts: at most `n₁` edges of the first kind
and `n₂` of the second kind at each island. -/
theorem island_sum_le {S : ι → Finset α} {E : κ → (ι → α) → Prop} [∀ k, DecidablePred (E k)]
    {scope : κ → Finset ι} {kind : κ → Bool} {q : ℕ} (hq : 0 < q) {n₁ n₂ : ℕ}
    (h₁ : ∀ k, kind k = true → prob S (E k) ≤ 16 / q)
    (h₂ : ∀ k, kind k = false → prob S (E k) ≤ 1024 / (q : ℝ) ^ 2)
    (c₁ : ∀ i, (univ.filter fun k => i ∈ scope k ∧ kind k = true).card ≤ n₁)
    (c₂ : ∀ i, (univ.filter fun k => i ∈ scope k ∧ kind k = false).card ≤ n₂) (i : ι) :
    ∑ k ∈ univ.filter (fun k => i ∈ scope k), prob S (E k) ≤
      n₁ * (16 / q) + n₂ * (1024 / (q : ℝ) ^ 2) := by
  rw [← sum_filter_add_sum_filter_not (univ.filter fun k => i ∈ scope k)
    (fun k => kind k = true), filter_filter, filter_filter]
  have e2 : (univ.filter fun k => i ∈ scope k ∧ ¬ kind k = true) =
      univ.filter fun k => i ∈ scope k ∧ kind k = false := by
    apply filter_congr
    intro k _
    simp
  rw [e2]
  gcongr ?_ + ?_
  · calc ∑ k ∈ univ.filter (fun k => i ∈ scope k ∧ kind k = true), prob S (E k)
        ≤ ∑ _k ∈ univ.filter (fun k => i ∈ scope k ∧ kind k = true), (16 / (q : ℝ)) :=
          sum_le_sum (fun k hk => h₁ k (mem_filter.mp hk).2.2)
      _ = (univ.filter fun k => i ∈ scope k ∧ kind k = true).card * (16 / (q : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n₁ * (16 / q) := by
          gcongr
          exact_mod_cast c₁ i
  · calc ∑ k ∈ univ.filter (fun k => i ∈ scope k ∧ kind k = false), prob S (E k)
        ≤ ∑ _k ∈ univ.filter (fun k => i ∈ scope k ∧ kind k = false), (1024 / (q : ℝ) ^ 2) :=
          sum_le_sum (fun k hk => h₂ k (mem_filter.mp hk).2.2)
      _ = (univ.filter fun k => i ∈ scope k ∧ kind k = false).card * (1024 / (q : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n₂ * (1024 / (q : ℝ) ^ 2) := by
          gcongr
          exact_mod_cast c₂ i

end Endpoint.External.Avoidance
