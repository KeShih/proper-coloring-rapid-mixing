import Proofs.RRMixTwo

/-! Mixing of the single-site chain under every feasible pinning, from tensorization at
all sets of free sites and a bounded increase of point probabilities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR
namespace Mix

open Forest.Low (op redraw_nn redraw_row redraw_bal op_steps op_steps_succ op_steps_zero Chain)

variable {n q : ℕ}

/-- Mixing time of the chain on S when the support lies in one fiber over S. -/
theorem mix_core {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) {W : Weight n q} (hW : ∀ x, 0 ≤ W x)
    (hm : 0 < mass W) {S : Finset (Fin n)} (hS : S.Nonempty)
    (fib : ∀ x y, 0 < W x → 0 < W y → agreeOff S x y)
    (dom : ∀ U ⊆ S, ∀ x y : Coloring n q, 0 < W x → 0 < W y → agreeOff U x y →
      ∀ i ∈ U, ∀ a, cnd W i y a ≤ K * mg W U x i a)
    (ht : tensorizes W S C) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) :
    mixesBy W (single W S) δ ((6 + C * (4 + 2 * Real.log (2 * K))) * nlog S.card δ) := by
  have h := single_chain hW hm hS
  have hk : (1:ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  set k : ℝ := (S.card : ℝ) with hkdef
  have hk0 : 0 < k := by linarith
  set A := Real.log (k / δ) with hA
  set L := Real.log (2 * K) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hkδ : 2 ≤ k / δ := by rw [le_div_iff₀ hδ]; linarith
  have hAh : 1/2 ≤ A := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ A := Real.log_le_log (by norm_num) hkδ
    linarith
  have hexpA : Real.exp (-A) = δ / k := by
    rw [Real.exp_neg, hA, Real.exp_log (by positivity), inv_div]
  let t₁ := ⌈2 * k * A⌉₊
  let t₂ := ⌈C * k * ((4 + 2 * L) * A)⌉₊
  have hkA : 1 ≤ 2 * (k * A) := by nlinarith
  have hCk : 0 < C * k := by positivity
  have key : near W (single W S) δ (t₁ + t₂) := by
    intro x hx
    have hprob : ∀ y, 0 < W y → redraw W S y y = prob W y := by
      intro y hy
      unfold redraw prob mass
      rw [if_pos (agree_refl S y)]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      rcases (hW z).eq_or_lt with hz | hz
      · rw [← hz, ite_self]
      · exact if_pos (fib y z hy hz)
    let r : Weight n q := fun y => ∑ i ∈ S, steps (miss W S i) t₁ x y
    have hr0 : ∀ y, 0 ≤ r y := fun y => sum_nonneg fun i _ =>
      steps_nn' (fun x y => div_nonneg (sum_nonneg fun j _ => redraw_nn hW {j} x y)
        (Nat.cast_nonneg _)) t₁ x y
    have hKk : (0:ℝ) ≤ K ^ S.card := by positivity
    have hb : ∀ y, steps (single W S) t₁ x y ≤ K ^ S.card * prob W y + r y := by
      intro y
      by_cases hs : steps (single W S) t₁ x y = 0
      · rw [hs]; exact add_nonneg (mul_nonneg hKk (h.prob_nn y)) (hr0 y)
      · have hy := h.steps_keep hx hs
        have := cover hW (by linarith) hS dom hy t₁ ∅ (empty_subset S) _ (good_ind K hy) x hx
        simpa only [op_ind, sdiff_empty, hprob y hy] using this
    have hr : ∑ y, r y ≤ δ / 2 := by
      simp only [r]
      rw [sum_comm, sum_congr rfl fun i hi => miss_mass hW hS hi t₁ hx, sum_const,
        nsmul_eq_mul]
      have h1 : 1 - 1 / k ≤ Real.exp (-(1/k)) := by
        linarith [Real.add_one_le_exp (-(1/k))]
      have h0 : 0 ≤ 1 - 1 / k := by
        rw [sub_nonneg, div_le_one hk0]; exact hk
      have h2 : (1 - 1/k) ^ t₁ ≤ Real.exp (-A) ^ 2 := by
        refine (pow_le_pow_left₀ h0 h1 t₁).trans ?_
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h3 : 2 * k * A ≤ t₁ := Nat.le_ceil _
        have h4 : 2 * A ≤ t₁ * (1/k) := by
          rw [mul_one_div, le_div_iff₀ hk0]; linarith
        push_cast; linarith
      rw [hexpA] at h2
      calc k * (1 - 1/k) ^ t₁ ≤ k * (δ / k) ^ 2 := mul_le_mul_of_nonneg_left h2 hk0.le
        _ = δ ^ 2 / k := by field_simp
        _ ≤ δ ^ 2 := div_le_self (sq_nonneg δ) hk
        _ ≤ δ / 2 := by nlinarith
    have hlog : Real.log (K ^ S.card + 1) ≤ k * L := by
      rw [hL, hkdef, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [mul_pow]
      have h1 : (1:ℝ) ≤ K ^ S.card := one_le_pow₀ hK
      have h2 : (2:ℝ) ≤ 2 ^ S.card := by
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS.card_pos
      nlinarith
    have hD : ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
        entropy W (op (steps (single W S) t₂) f) ≤
          Real.exp (-(t₂ / (C * k))) * entropy W f :=
      fun f hf => entropy_decay hW hm hS hC ht t₂ hf
    have hDs : 4 * (Real.exp (-(t₂ / (C * k))) * Real.log (K ^ S.card + 1)) ≤ δ ^ 2 := by
      have h1 : Real.exp (-(t₂ / (C * k))) ≤ (δ / k) ^ 4 * Real.exp (-L) := by
        rw [← hexpA, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h3 : C * k * ((4 + 2 * L) * A) ≤ t₂ := Nat.le_ceil _
        have h4 : (4 + 2 * L) * A ≤ t₂ / (C * k) := by
          rw [le_div_iff₀ hCk]; linarith
        have h5 : L ≤ 2 * L * A := by nlinarith
        push_cast; linarith
      have h2 : Real.exp (-L) * L ≤ 1 := by
        have h3 := Real.add_one_le_exp L
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos L)]; linarith
      have hd0 : 0 ≤ (δ / k) ^ 4 := by positivity
      calc 4 * (Real.exp (-(t₂ / (C * k))) * Real.log (K ^ S.card + 1))
          ≤ 4 * (((δ / k) ^ 4 * Real.exp (-L)) * (k * L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul h1 hlog (Real.log_nonneg (by linarith)) (by positivity)
        _ = 4 * ((δ / k) ^ 4 * k) * (Real.exp (-L) * L) := by ring
        _ ≤ 4 * ((δ / k) ^ 4 * k) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (δ ^ 4 / k ^ 3) := by field_simp
        _ ≤ 4 * δ ^ 4 := mul_le_mul_of_nonneg_left
            (div_le_self (by positivity) (one_le_pow₀ hk)) (by norm_num)
        _ ≤ δ ^ 2 := by
            have h6 : δ ^ 2 ≤ 1/4 := by nlinarith
            nlinarith [sq_nonneg δ]
    have := two_stage h hx hKk hr0 hr hb (Real.exp_nonneg _) hD hδ.le hDs
    linarith
  have hex : ∃ t, near W (single W S) δ t := ⟨_, key⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩, ?_⟩
  have h1 : ((Nat.find hex : ℕ) : ℝ) ≤ t₁ + t₂ := by exact_mod_cast Nat.find_min' hex key
  have h2 : (t₁ : ℝ) < 2 * k * A + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (t₂ : ℝ) < C * k * ((4 + 2 * L) * A) + 1 := Nat.ceil_lt_add_one (by positivity)
  calc ((Nat.find hex : ℕ) : ℝ) ≤ 6 * (k * A) + C * k * ((4 + 2 * L) * A) := by linarith
    _ = _ := by unfold nlog; ring

/-- On subsets of S the conditional laws of W and of a pinned law agree. -/
theorem redraw_pin (W : Weight n q) {S F : Finset (Fin n)} (hF : F ⊆ S) {a x : Coloring n q}
    (hx : agreeOff S x a) : redraw (pin W S a) F x = redraw W F x := by
  have e : ∀ z, agreeOff F x z → pin W S a z = W z := fun z hz =>
    if_pos (agree_trans (agree_symm (agree_mono hF hz)) hx)
  have e' : ∀ z, (if agreeOff F x z then pin W S a z else 0) =
      if agreeOff F x z then W z else 0 := fun z => by
    split_ifs with hz; exacts [e z hz, rfl]
  funext y
  unfold redraw
  simp only [e']
  split_ifs with hy
  · rw [e y hy]
  · rfl

end Mix

open Mix in
theorem mix (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (n q : ℕ) (W : Weight n q), (∀ x, 0 ≤ W x) → 0 < mass W →
      (∀ (U : Finset (Fin n)) (x y : Coloring n q), 0 < W x → 0 < W y → agreeOff U x y →
        ∀ i ∈ U, ∀ a, cnd W i y a ≤ K * mg W U x i a) →
      TensorAll W C → pinnedBounds W C' := by
  have hL0 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hC' : C ≤ 6 + C * (4 + 2 * Real.log (2 * K)) := by nlinarith
  refine ⟨6 + C * (4 + 2 * Real.log (2 * K)), by linarith, ?_⟩
  intro n q W hW _ dom hT S a hS hp
  have hpn : ∀ x, 0 ≤ pin W S a x := fun x => by
    unfold pin; split_ifs; exacts [hW x, le_rfl]
  have hsupp : ∀ x, 0 < pin W S a x → agreeOff S x a ∧ 0 < W x := by
    intro x hx
    unfold pin at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd hx (lt_irrefl _)
  have ht := tensorizes_pin hW hT S a hp
  refine ⟨fun f hf => (ht f hf).trans (mul_le_mul_of_nonneg_right hC' ?_),
    fun δ hδ hδ2 => ?_⟩
  · refine sum_nonneg fun i _ => ?_
    rw [siteEntropy_eq hpn]
    exact En_nonneg hpn {i} hf
  · refine mix_core hK hC hpn hp hS
      (fun x y hx hy => agree_trans (hsupp x hx).1 (agree_symm (hsupp y hy).1)) ?_ ht hδ hδ2
    intro U hU x y hx hy hxy i hi c
    have := dom U x y (hsupp x hx).2 (hsupp y hy).2 hxy i hi c
    unfold cnd mg at this ⊢
    rwa [redraw_pin W (singleton_subset_iff.mpr (hU hi)) (hsupp y hy).1,
      redraw_pin W hU (hsupp x hx).1]

end Forest.RR
