import Endpoint.External.DiscoveryProcess

/-! # Incidences of undiscovered users, `explore:incidence`

For a discovered superblock `i` the large-incidence stage leaves no user
with `d_i(v) > ξ q` in an undiscovered core block, and the bin `ℓ` leaves
at most `s_{iℓ} - 1 < Q (|V_{iℓ}|/q + ℓ + 1)` such users, each with
`d_i(v) ≤ 2^{-ℓ} q`. Since `Σ_ℓ 2^{-ℓ} |V_{iℓ}| ≤ 2 λ_∂ q` by the lower ends
of the bins and the boundary bound, and `Σ_{ℓ ≥ ℓ₀} 2^{-ℓ}(ℓ+1) = 2(ℓ₀+2)/2^{ℓ₀}`,
the undiscovered users send at most `q Q (2 λ_∂ + 2(ℓ₀+2)/2^{ℓ₀}) ≤ 0.01 q`
edges to `Y_i`.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `2^{ℓ₀} ≤ 1/ξ < 2^{ℓ₀+1}`. -/
theorem ℓ0_spec : (2 : ℝ) ^ E.ℓ0 ≤ 1 / E.ξ ∧ 1 / E.ξ < 2 ^ (E.ℓ0 + 1) := by
  have hξ := E.ξpos
  have hξ1 := E.ξlt
  have h1 : (1 : ℝ) ≤ 1 / E.ξ := by rw [le_div_iff₀ hξ]; linarith
  have hfl : 1 ≤ ⌊1 / E.ξ⌋₊ := Nat.le_floor (by simpa using h1)
  have hne : ⌊1 / E.ξ⌋₊ ≠ 0 := by omega
  constructor
  · have h := Nat.pow_log_le_self 2 hne
    have h' : ((2 ^ E.ℓ0 : ℕ) : ℝ) ≤ (⌊1 / E.ξ⌋₊ : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact le_trans h' (Nat.floor_le (by positivity))
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊1 / E.ξ⌋₊
    have h' : ⌊1 / E.ξ⌋₊ + 1 ≤ 2 ^ (E.ℓ0 + 1) := h
    have h'' : ((⌊1 / E.ξ⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (E.ℓ0 + 1) : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h''

private theorem bins_nodup : E.bins.Nodup := List.nodup_range.filter _

private theorem mem_bins {ℓ : ℕ} : ℓ ∈ E.bins ↔ ℓ ≤ q ∧ E.ℓ0 ≤ ℓ := by
  simp [bins]

private theorem bins_sum (f : ℕ → ℝ) : (E.bins.map f).sum = ∑ ℓ ∈ E.bins.toFinset, f ℓ :=
  (List.sum_toFinset f E.bins_nodup).symm

private theorem degIn_eq_sum (B : Finset W) (v : W) :
    degIn G B v = ∑ u ∈ B, if G.Adj v u then 1 else 0 := by
  unfold degIn
  rw [← Finset.card_filter]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private theorem edgesTo_comm (A B : Finset W) : edgesTo G A B = edgesTo G B A := by
  unfold edgesTo
  simp only [degIn_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

private theorem tail_closed (m : ℕ) : ∀ k : ℕ,
    ∑ t ∈ Finset.range k, (((m + t : ℕ) : ℝ) + 1) / 2 ^ (m + t) =
      2 * ((m : ℝ) + 2) / 2 ^ m - 2 * (((m + k : ℕ) : ℝ) + 2) / 2 ^ (m + k)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, tail_closed m k, ← add_assoc, pow_succ]
    push_cast
    field_simp
    ring

/-- The bins cover all exterior core positions with `0 < d_i(v) ≤ ξ q`. -/
theorem bins_cover (i : Fin E.F.N) {v : W} (hv : v ∈ E.core) (hvi : v ∉ E.sb i)
    (hpos : 0 < E.d i v) (hle : (E.d i v : ℝ) ≤ E.ξ * q) :
    ∃ ℓ ∈ E.bins, v ∈ E.binSet i ℓ := by
  have hξ := E.ξpos
  obtain ⟨h0, -⟩ := E.ℓ0_spec
  have hdr : (0 : ℝ) < E.d i v := by exact_mod_cast hpos
  have h2d : 2 ^ E.ℓ0 * E.d i v ≤ q := by
    have : (2 : ℝ) ^ E.ℓ0 * E.d i v ≤ q := by
      calc (2 : ℝ) ^ E.ℓ0 * E.d i v ≤ (1 / E.ξ) * (E.ξ * q) :=
            mul_le_mul h0 hle hdr.le (by positivity)
        _ = q := by field_simp
    exact_mod_cast this
  have hdq : E.d i v ≤ q := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h2d
  have hqd : q / E.d i v ≠ 0 := (Nat.div_pos hdq hpos).ne'
  set ℓ := Nat.log 2 (q / E.d i v) with hℓ
  have hlo : 2 ^ ℓ * E.d i v ≤ q :=
    (Nat.le_div_iff_mul_le hpos).mp (Nat.pow_log_le_self 2 hqd)
  have hhi : q < 2 ^ (ℓ + 1) * E.d i v :=
    (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hℓ0 : E.ℓ0 ≤ ℓ :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.le_div_iff_mul_le hpos).mpr h2d)
  have hℓq : ℓ ≤ q :=
    (Nat.lt_two_pow_self.trans_le
      ((Nat.pow_log_le_self 2 hqd).trans (Nat.div_le_self _ _))).le
  refine ⟨ℓ, E.mem_bins.mpr ⟨hℓq, hℓ0⟩, ?_⟩
  simp only [binSet, mem_filter]
  refine ⟨hv, hvi, ?_, le_min ?_ hle⟩
  · rw [div_lt_iff₀ (by positivity), mul_comm]
    exact_mod_cast hhi
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hlo

/-- The lower ends of the bins: `Σ_ℓ 2^{-ℓ} |V_{iℓ}| ≤ 2 λ_∂ q`. -/
theorem bins_weight (i : Fin E.F.N) :
    ((E.bins.map fun ℓ => ((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ).sum) ≤ 2 * E.lam * q := by
  rw [E.bins_sum]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hemp : ∀ ℓ, E.binSet i ℓ = ∅ := by
      intro ℓ
      ext v
      simp only [binSet, mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨-, -, h1, h2⟩
      have := lt_of_lt_of_le h1 h2
      simp [hq] at this
    simp [hemp, hq]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hbin : ∀ ℓ, ((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ * q ≤
      ∑ v ∈ E.binSet i ℓ, 2 * (E.d i v : ℝ) := by
    intro ℓ
    rw [div_mul_eq_mul_div, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_div]
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [binSet, mem_filter] at hv
    have h1 := hv.2.2.1
    rw [div_lt_iff₀ (by positivity), pow_succ] at h1
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hdisj' : ∀ ℓ ℓ', ℓ < ℓ' → Disjoint (E.binSet i ℓ) (E.binSet i ℓ') := by
    intro ℓ ℓ' hlt
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [binSet, mem_filter] at hv hv'
    have h1 := hv.2.2.1
    have h2 := le_trans hv'.2.2.2 (min_le_left _ _)
    have h3 : (q : ℝ) / 2 ^ ℓ' ≤ q / 2 ^ (ℓ + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hlt)
    linarith
  have hdisj : Set.PairwiseDisjoint (↑E.bins.toFinset) (E.binSet i) := by
    intro ℓ _ ℓ' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj' _ _ h
    · exact (hdisj' _ _ h).symm
  have hsub : E.bins.toFinset.biUnion (E.binSet i) ⊆ (E.F.Y i)ᶜ := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨ℓ, -, hv⟩ := hv
    simp only [binSet, mem_filter] at hv
    rw [Finset.mem_compl]
    intro hY
    exact hv.2.1 (by unfold sb; exact Finset.mem_union_left _ hY)
  have hedge : ∑ v ∈ (E.F.Y i)ᶜ, (E.d i v : ℝ) ≤ E.lam * q ^ 2 := by
    have := E.F.boundary i
    rw [edgesTo_comm] at this
    unfold edgesTo at this
    push_cast at this
    exact this
  have key : (∑ ℓ ∈ E.bins.toFinset, ((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ) * q ≤
      (2 * E.lam * q) * q := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ ℓ ∈ E.bins.toFinset, ∑ v ∈ E.binSet i ℓ, 2 * (E.d i v : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => hbin ℓ
      _ = ∑ v ∈ E.bins.toFinset.biUnion (E.binSet i), 2 * (E.d i v : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ v ∈ (E.F.Y i)ᶜ, 2 * (E.d i v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 2 * ∑ v ∈ (E.F.Y i)ᶜ, (E.d i v : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 2 * (E.lam * q ^ 2) := by linarith
      _ = (2 * E.lam * q) * q := by ring
  exact le_of_mul_le_mul_right key hqr

private theorem bins_tail_conv :
    ((E.bins.map fun ℓ => ((ℓ : ℝ) + 1) / 2 ^ ℓ).sum) =
      ((E.bins.map fun ℓ : ℕ => ((ℓ : ℝ) + 1) / 2 ^ ℓ).sum) := by
  simp only [bind_pure_comp, List.map_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  simp [Real.rpow_natCast]

/-- The tail `Σ_{ℓ ≥ ℓ₀} (ℓ + 1)/2^ℓ = 2(ℓ₀ + 2)/2^{ℓ₀}` bounds the bin sum. -/
theorem bins_tail :
    ((E.bins.map fun ℓ => ((ℓ : ℝ) + 1) / 2 ^ ℓ).sum) ≤ 2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0 := by
  rw [E.bins_tail_conv, E.bins_sum]
  have hB : E.bins.toFinset = Finset.Ico E.ℓ0 (q + 1) := by
    ext ℓ
    rw [List.mem_toFinset, E.mem_bins, Finset.mem_Ico]
    omega
  rw [hB, Finset.sum_Ico_eq_sum_range, tail_closed]
  have : 0 ≤ 2 * (((E.ℓ0 + (q + 1 - E.ℓ0) : ℕ) : ℝ) + 2) / 2 ^ (E.ℓ0 + (q + 1 - E.ℓ0)) := by
    positivity
  linarith

/-- A failed or exhausted bin leaves fewer than `Q (|V_{iℓ}|/q + ℓ + 1)` users. -/
theorem bin_leftover (i : Fin E.F.N) (ℓ n : ℕ) (hn : n < E.need (Sum.inl i) (Stage.bin ℓ)) :
    (n : ℝ) < E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) := by
  have hQ := E.Qge
  have hx : (1 : ℝ) ≤ E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) := by
    have h0 : (0 : ℝ) ≤ (E.binSet i ℓ).card / (q : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  simp only [need, thresh] at hn
  rcases lt_max_iff.mp hn with h | h
  · have : n = 0 := by omega
    subst this
    simp only [Nat.cast_zero]
    linarith
  · exact Nat.lt_ceil.mp h

/-- `explore:incidence`, first inequality. -/
theorem incidence (X : W → ℕ) {j : W} (i : Fin E.F.N) (hi : Sum.inl i ∈ E.U X j) :
    (∑ v ∈ E.core with E.blk v ∉ E.U X j ∧ E.IsUser X v, (E.d i v : ℝ)) ≤
      q * E.Q * (2 * E.lam + 2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0) := by
  set T := E.core.filter (fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v) with hT
  have hfound : Sum.inl i ∈ E.found X j := List.mem_toFinset.mp hi
  have hQ := E.Qge
  have hlam : 0 < E.lam := by
    unfold lam
    have := E.F.ηpos
    have := E.F.χpos
    positivity
  -- members of `T` lie outside the superblock `i`
  have hout : ∀ v ∈ T, v ∉ E.sb i := by
    intro v hv hvi
    have hbl : E.blk v = Sum.inl i := by
      have h : ∃ i', v ∈ E.sb i' := ⟨i, hvi⟩
      unfold blk
      rw [dif_pos h]
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (E.sb_disjoint hne) h.choose_spec hvi
    simp only [hT, mem_filter] at hv
    exact hv.2.1 (hbl ▸ hi)
  -- the large-incidence stage leaves no user with `d_i(v) > ξ q`
  have hlarge : ∀ v ∈ T, (E.d i v : ℝ) ≤ E.ξ * q := by
    intro v hv
    by_contra hgt
    rw [not_le] at hgt
    have hst := E.stage_final X j hfound (σ := Stage.large) (by simp [stages])
    simp only [testSet, need] at hst
    have hmem : v ∈ (E.largeSet i).filter fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v := by
      have hvo := hout v hv
      simp only [hT, mem_filter] at hv
      simp only [largeSet, mem_filter]
      exact ⟨⟨hv.1, hvo, hgt⟩, hv.2⟩
    have := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · have h1 : (∑ v ∈ T, (E.d i v : ℝ)) ≤ ∑ v ∈ T, E.ξ * q := Finset.sum_le_sum hlarge
    simp only [hq0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul] at h1 ⊢
    exact h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hcov : ∀ v ∈ T, (E.d i v : ℝ) ≤
      ∑ ℓ ∈ E.bins.toFinset, if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0 := by
    intro v hv
    rcases Nat.eq_zero_or_pos (E.d i v) with h0 | hpos
    · rw [h0]
      simp
    · have hvo := hout v hv
      have hvl := hlarge v hv
      simp only [hT, mem_filter] at hv
      obtain ⟨ℓ, hℓ, hvℓ⟩ := E.bins_cover i hv.1 hvo hpos hvl
      have hmem : ℓ ∈ E.bins.toFinset := List.mem_toFinset.mpr hℓ
      calc (E.d i v : ℝ) = (if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0) := by
            rw [if_pos hvℓ]
        _ ≤ _ := Finset.single_le_sum
            (f := fun ℓ => if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0)
            (fun ℓ _ => by split_ifs <;> positivity) hmem
  have hper : ∀ ℓ ∈ E.bins.toFinset,
      (∑ v ∈ T, if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0) ≤
        E.Q * (((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ) + q * E.Q * (((ℓ : ℝ) + 1) / 2 ^ ℓ) := by
    intro ℓ hℓ
    have hℓ' : ℓ ∈ E.bins := List.mem_toFinset.mp hℓ
    rw [← Finset.sum_filter]
    have hcard : ((T.filter fun v => v ∈ E.binSet i ℓ).card : ℝ) <
        E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) := by
      apply E.bin_leftover i ℓ
      have hst := E.stage_final X j hfound (σ := Stage.bin ℓ) (by simp [stages, hℓ'])
      simp only [testSet] at hst
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hst
      intro v hv
      simp only [hT, mem_filter] at hv ⊢
      exact ⟨hv.2, hv.1.2⟩
    have hsum : (∑ v ∈ T.filter fun v => v ∈ E.binSet i ℓ, (E.d i v : ℝ)) ≤
        (T.filter fun v => v ∈ E.binSet i ℓ).card * ((q : ℝ) / 2 ^ ℓ) := by
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro v hv
      simp only [mem_filter, binSet] at hv
      exact le_trans hv.2.2.2.2 (min_le_left _ _)
    calc _ ≤ (T.filter fun v => v ∈ E.binSet i ℓ).card * ((q : ℝ) / 2 ^ ℓ) := hsum
      _ ≤ E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) * ((q : ℝ) / 2 ^ ℓ) :=
          mul_le_mul_of_nonneg_right hcard.le (by positivity)
      _ = _ := by field_simp; ring
  have h1 := E.bins_weight i
  have h2 := E.bins_tail
  rw [E.bins_sum] at h1
  rw [E.bins_tail_conv, E.bins_sum] at h2
  have hQ0 : 0 ≤ E.Q := by linarith
  have hqQ : 0 ≤ (q : ℝ) * E.Q := mul_nonneg hqr.le hQ0
  calc (∑ v ∈ T, (E.d i v : ℝ))
      ≤ ∑ v ∈ T, ∑ ℓ ∈ E.bins.toFinset, if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0 :=
        Finset.sum_le_sum hcov
    _ = ∑ ℓ ∈ E.bins.toFinset, ∑ v ∈ T, if v ∈ E.binSet i ℓ then (E.d i v : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ ℓ ∈ E.bins.toFinset, (E.Q * (((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ) +
          q * E.Q * (((ℓ : ℝ) + 1) / 2 ^ ℓ)) := Finset.sum_le_sum hper
    _ = E.Q * ∑ ℓ ∈ E.bins.toFinset, ((E.binSet i ℓ).card : ℝ) / 2 ^ ℓ +
          q * E.Q * ∑ ℓ ∈ E.bins.toFinset, ((ℓ : ℝ) + 1) / 2 ^ ℓ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ E.Q * (2 * E.lam * q) + q * E.Q * (2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hQ0) (mul_le_mul_of_nonneg_left h2 hqQ)
    _ = _ := by ring

/-- `explore:incidence`: at most `0.01 q` incidences, given the choice of `Q, ξ, λ_∂`. -/
theorem incidence_small (X : W → ℕ) {j : W} (i : Fin E.F.N) (hi : Sum.inl i ∈ E.U X j)
    (hc : E.Q * (2 * E.lam + 2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0) ≤ 1 / 100) :
    (∑ v ∈ E.core with E.blk v ∉ E.U X j ∧ E.IsUser X v, (E.d i v : ℝ)) ≤ q / 100 := by
  have h := E.incidence X i hi
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc _ ≤ _ := h
    _ = q * (E.Q * (2 * E.lam + 2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0)) := by ring
    _ ≤ q * (1 / 100) := mul_le_mul_of_nonneg_left hc hq
    _ = q / 100 := by ring

end Explorer

end Endpoint.External.Discovery
