import Potts.Sampling.Kernel
import Potts.Sampling.Run

/-! # The fair-bit step and its distance to the ideal kernel

* `lawOf (tstep …) = implKernel`: a uniform ticket decodes to independent
  flags with the rounded probabilities, a fair hold coin, a uniform ordered
  pair below `2^r`, the threshold `thrOf` and fair coins.
* The implemented threshold has tails `⌊2^D/m⌋ / 2^D`, within `2^{-D}` of `1/m`,
  so its law is within `2N/2^D` of `thr N` in `ℓ¹`.
* Per step, uniformly in the state,
  `Σ_y |kernel x y - implKernel x y| ≤ 2 (m + 2n + 1) / 2^D`
  with `m` edges and `n` sites.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_ticket (r D : ℕ) : Fintype.card (Ticket V r D) = 2 ^ bitsPerStep V r D := by
  simp only [Ticket, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    bitsPerStep]
  ring

theorem thrOf_mem {D N : ℕ} (hN : 1 ≤ N) (u : Fin (2 ^ D)) : thrOf D N u ∈ Icc 1 N := by
  have hu := u.isLt
  have h1 : 1 ≤ 2 ^ D / (u.val + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp only [thrOf, mem_Icc]
  exact ⟨le_min hN h1, min_le_left _ _⟩

theorem thrRound_nonneg (D N k : ℕ) : 0 ≤ thrRound D N k := by
  unfold thrRound
  positivity

theorem sum_thrRound {D N : ℕ} (hN : 1 ≤ N) : ∑ k ∈ Icc 1 N, thrRound D N k = 1 := by
  unfold thrRound
  rw [← sum_div, ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (2 ^ D)))) (t := Icc 1 N)
      (fun u _ => mem_coe.mpr (thrOf_mem hN u))]
  simp

/-- Tails of the ideal threshold law. -/
private def tailI (N m : ℕ) : ℝ := if m ≤ N then 1 / (m : ℝ) else 0

/-- Tails of the implemented threshold law. -/
private def tailR (D N m : ℕ) : ℝ := if m ≤ N then ((2 ^ D / m : ℕ) : ℝ) / 2 ^ D else 0

private theorem thr_eq_tail {N k : ℕ} (hk : k ∈ Icc 1 N) :
    thr N k = tailI N k - tailI N (k + 1) := by
  have hkN := (mem_Icc.mp hk).2
  unfold thr tailI
  rw [if_pos hkN]
  by_cases hlt : k < N
  · rw [if_pos hlt, if_pos (by omega)]
    push_cast
    ring
  · rw [if_neg hlt, if_neg (by omega)]

/-- The number of blocks whose threshold is at least `m`. -/
private theorem card_ge_thrOf {D N m : ℕ} (hm : 1 ≤ m) :
    (univ.filter fun u : Fin (2 ^ D) => m ≤ thrOf D N u).card =
      if m ≤ N then 2 ^ D / m else 0 := by
  split_ifs with hmN
  · have hset : (univ.filter fun u : Fin (2 ^ D) => m ≤ thrOf D N u) =
        univ.filter fun u : Fin (2 ^ D) => u.val < 2 ^ D / m := by
      ext u
      simp only [mem_filter, mem_univ, true_and, thrOf, le_min_iff]
      rw [Nat.le_div_iff_mul_le (by omega), Nat.lt_iff_add_one_le,
        Nat.le_div_iff_mul_le (by omega), mul_comm]
      exact ⟨fun h => h.2, fun h => ⟨hmN, h⟩⟩
    rw [hset, Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self _ _)]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ h
    exact hmN (h.trans (min_le_left _ _))

private theorem thrRound_eq_tail {D N k : ℕ} (hk : 1 ≤ k) :
    thrRound D N k = tailR D N k - tailR D N (k + 1) := by
  have hunion : (univ.filter fun u : Fin (2 ^ D) => k ≤ thrOf D N u) =
      (univ.filter fun u : Fin (2 ^ D) => thrOf D N u = k) ∪
        univ.filter fun u : Fin (2 ^ D) => k + 1 ≤ thrOf D N u := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have hdisj : Disjoint (univ.filter fun u : Fin (2 ^ D) => thrOf D N u = k)
      (univ.filter fun u : Fin (2 ^ D) => k + 1 ≤ thrOf D N u) := by
    rw [disjoint_filter]
    intro u _ h
    omega
  have hcard := card_union_of_disjoint hdisj
  rw [← hunion, card_ge_thrOf hk, card_ge_thrOf (by omega : 1 ≤ k + 1)] at hcard
  unfold thrRound tailR
  have hc : ((univ.filter fun u : Fin (2 ^ D) => thrOf D N u = k).card : ℝ) =
      ((if k ≤ N then 2 ^ D / k else 0 : ℕ) : ℝ) -
        ((if k + 1 ≤ N then 2 ^ D / (k + 1) else 0 : ℕ) : ℝ) := by
    rw [hcard]
    push_cast
    ring
  rw [hc, sub_div]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem abs_tail_sub {D N m : ℕ} (hm : 1 ≤ m) :
    |tailI N m - tailR D N m| ≤ 1 / 2 ^ D := by
  unfold tailI tailR
  split_ifs
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hD : (0 : ℝ) < 2 ^ D := by positivity
    set q := 2 ^ D / m with hq
    have h1 : q * m ≤ 2 ^ D := Nat.div_mul_le_self _ _
    have h2 : 2 ^ D < (q + 1) * m := by
      have := Nat.div_add_mod (2 ^ D) m
      have := Nat.mod_lt (2 ^ D) (show 0 < m by omega)
      nlinarith
    have h1' : (q : ℝ) * m ≤ 2 ^ D := by exact_mod_cast h1
    have h2' : (2 : ℝ) ^ D < ((q : ℝ) + 1) * m := by exact_mod_cast h2
    have hlo : (q : ℝ) / 2 ^ D ≤ 1 / m := by
      rw [div_le_div_iff₀ hD hm']
      linarith
    have hhi : 1 / (m : ℝ) ≤ ((q : ℝ) + 1) / 2 ^ D := by
      rw [div_le_div_iff₀ hm' hD]
      linarith
    have e : ((q : ℝ) + 1) / 2 ^ D = q / 2 ^ D + 1 / 2 ^ D := by ring
    have hpos : (0 : ℝ) ≤ 1 / 2 ^ D := by positivity
    rw [abs_le]
    constructor <;> linarith
  · simp

/-- The implemented threshold law is `2N / 2^D`-close to the ideal one. -/
theorem sum_abs_thr_sub (D : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, |thr N k - thrRound D N k| ≤ 2 * N / 2 ^ D := by
  have hterm : ∀ k ∈ Icc 1 N, |thr N k - thrRound D N k| ≤ 2 / 2 ^ D := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    rw [thr_eq_tail hk, thrRound_eq_tail hk1]
    have e : tailI N k - tailI N (k + 1) - (tailR D N k - tailR D N (k + 1)) =
        (tailI N k - tailR D N k) - (tailI N (k + 1) - tailR D N (k + 1)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_tail_sub (D := D) (N := N) hk1
    have := abs_tail_sub (D := D) (N := N) (show 1 ≤ k + 1 by omega)
    rw [show (2 : ℝ) / 2 ^ D = 1 / 2 ^ D + 1 / 2 ^ D by ring]
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [show N + 1 - 1 = N by omega]
  apply le_of_eq
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p r D : ℕ)

theorem tstep_mem {x : V → ℕ} (hx : x ∈ states A p) (ω : Ticket V r D) :
    tstep G β lam A p r D x ω ∈ states A p := by
  unfold tstep
  split_ifs
  · exact hx
  · exact move_mem_states hx _ _ _ _ _

omit [Fintype V] [DecidableEq V] in
/-- Pushing a sum over a finite type forward along a map into `s`. -/
private theorem sum_push {X Y : Type*} [Fintype X] [DecidableEq Y] (s : Finset Y) (φ : X → Y)
    (hφ : ∀ x, φ x ∈ s) (g : Y → ℝ) :
    ∑ x : X, g (φ x) = ∑ y ∈ s, ((univ.filter fun x => φ x = y).card : ℝ) * g y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := s) (fun x _ => hφ x)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (fun x hx => congrArg g (mem_filter.mp hx).2), sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] in
private theorem four_pow (r : ℕ) : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by
  rw [← mul_pow]
  norm_num

/-- Counting the hold coin, the pair, the threshold block and the coins. -/
private theorem inner_count (F : Finset (Sym2 V) × Finset V) (x y : V → ℕ) :
    (∑ h : Bool, ∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ u : Fin (2 ^ D), ∑ c : V → Bool,
      if (if h = true then x else move A p F x a b (thrOf D (nThr V) u) c) = y
        then (1 : ℝ) else 0) =
      2 * 4 ^ r * 2 ^ D * 2 ^ Fintype.card V *
        moveKernel A p r (thrRound D (nThr V)) F x y := by
  have hN : 1 ≤ nThr V := by simp [nThr]
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hpush : ∀ (a b : Fin (2 ^ r)), (∑ u : Fin (2 ^ D), ∑ c : V → Bool,
      if move A p F x a b (thrOf D (nThr V) u) c = y then (1 : ℝ) else 0) =
      ∑ k ∈ Icc 1 (nThr V),
        ((univ.filter fun u : Fin (2 ^ D) => thrOf D (nThr V) u = k).card : ℝ) *
          ∑ c : V → Bool, if move A p F x a b k c = y then (1 : ℝ) else 0 :=
    fun a b => sum_push (Icc 1 (nThr V)) (thrOf D (nThr V)) (thrOf_mem hN)
      (fun k => ∑ c : V → Bool, if move A p F x a b k c = y then (1 : ℝ) else 0)
  simp only [hpush]
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hn : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have e : ∀ (a b : Fin (2 ^ r)) (k : ℕ),
      thrRound D (nThr V) k * ((∑ c : V → Bool,
        if move A p F x a b k c = y then (1 : ℝ) else 0) / 2 ^ Fintype.card V) =
      ((univ.filter fun u : Fin (2 ^ D) => thrOf D (nThr V) u = k).card : ℝ) *
          (∑ c : V → Bool, if move A p F x a b k c = y then (1 : ℝ) else 0) /
        (2 ^ D * 2 ^ Fintype.card V) := by
    intro a b k
    unfold thrRound
    rw [div_mul_div_comm]
  unfold moveKernel
  simp only [e, ← sum_div]
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  rw [four_pow]
  field_simp

variable {G β lam} in
/-- The law of the fair-bit step is the implemented kernel. -/
theorem lawOf_tstep (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x y : V → ℕ) :
    lawOf (tstep G β lam A p r D) x y = implKernel G β lam A p r D x y := by
  have hE := edgeProb_mem hβ x
  have hV := siteProb_mem p hlam x
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  set K0 : ℝ := 2 * 4 ^ r * 2 ^ D * 2 ^ Fintype.card V with hK0
  have hK0pos : 0 < K0 := by positivity
  set mk : Finset (Sym2 V) × Finset V → ℝ :=
    fun F => moveKernel A p r (thrRound D (nThr V)) F x y with hmk
  set SE : (Sym2 V → Fin (2 ^ D)) → Finset (Sym2 V) :=
    fun ue => univ.filter fun e => (ue e).val < ⌊edgeProb G β x e * 2 ^ D⌋₊ with hSE
  set SV : (V → Fin (2 ^ D)) → Finset V :=
    fun uv => univ.filter fun v => (uv v).val < ⌊siteProb lam p x v * 2 ^ D⌋₊ with hSV
  set bE : Finset (Sym2 V) → ℝ := bprod fun e => roundDown D (edgeProb G β x e) with hbE
  set bV : Finset V → ℝ := bprod fun v => roundDown D (siteProb lam p x v) with hbV
  have hsum : (∑ ω : Ticket V r D, if tstep G β lam A p r D x ω = y then (1 : ℝ) else 0) =
      ∑ ue : Sym2 V → Fin (2 ^ D), ∑ uv : V → Fin (2 ^ D), K0 * mk (SE ue, SV uv) := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun ue _ => sum_congr rfl fun uv _ => ?_
    rw [hK0, hmk, ← inner_count]
    rfl
  have hcardE : ∀ S, ((univ.filter fun ue => SE ue = S).card : ℝ) =
      bE S * (2 ^ D : ℝ) ^ Fintype.card (Sym2 V) := by
    intro S
    rw [hbE, bprod_roundDown hE S, div_mul_cancel₀ _ (by positivity)]
  have hcardV : ∀ T, ((univ.filter fun uv => SV uv = T).card : ℝ) =
      bV T * (2 ^ D : ℝ) ^ Fintype.card V := by
    intro T
    rw [hbV, bprod_roundDown hV T, div_mul_cancel₀ _ (by positivity)]
  have hpush : (∑ ue : Sym2 V → Fin (2 ^ D), ∑ uv : V → Fin (2 ^ D), K0 * mk (SE ue, SV uv)) =
      ∑ T : Finset V, ∑ S : Finset (Sym2 V),
        (bV T * (2 ^ D : ℝ) ^ Fintype.card V) *
          ((bE S * (2 ^ D : ℝ) ^ Fintype.card (Sym2 V)) * (K0 * mk (S, T))) := by
    have h1 : ∀ ue : Sym2 V → Fin (2 ^ D), (∑ uv : V → Fin (2 ^ D), K0 * mk (SE ue, SV uv)) =
        ∑ T : Finset V, (bV T * (2 ^ D : ℝ) ^ Fintype.card V) * (K0 * mk (SE ue, T)) := by
      intro ue
      refine (sum_push univ SV (fun _ => mem_univ _) (fun T => K0 * mk (SE ue, T))).trans ?_
      exact sum_congr rfl fun T _ => by rw [hcardV]
    rw [sum_congr rfl fun ue _ => h1 ue, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    have hET : ∑ ue : Sym2 V → Fin (2 ^ D), K0 * mk (SE ue, T) =
        ∑ S : Finset (Sym2 V), (bE S * (2 ^ D : ℝ) ^ Fintype.card (Sym2 V)) * (K0 * mk (S, T)) := by
      refine (sum_push univ SE (fun _ => mem_univ _) (fun S => K0 * mk (S, T))).trans ?_
      exact sum_congr rfl fun S _ => by rw [hcardE]
    rw [← mul_sum, hET, mul_sum]
  have hcardT : (Fintype.card (Ticket V r D) : ℝ) =
      (2 ^ D : ℝ) ^ Fintype.card V * ((2 ^ D : ℝ) ^ Fintype.card (Sym2 V) * K0) := by
    simp only [Ticket, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [hK0, four_pow]
    ring
  unfold lawOf
  rw [hsum, hpush, hcardT]
  simp only [implKernel, kernelWith, flagLaw, Fintype.sum_prod_type]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [hmk, hbE, hbV]
  field_simp

variable {G β lam} in
theorem implKernel_stoch (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) : Stoch (states A p) (implKernel G β lam A p r D) := by
  have hN : 1 ≤ nThr V := by simp [nThr]
  exact kernelWith_stoch A p r (fun x e => roundDown_mem (edgeProb_mem hβ x e))
    (fun x v => roundDown_mem (siteProb_mem p hlam x v)) (fun k _ => thrRound_nonneg D _ k)
    (sum_thrRound hN)

/-- Splitting a difference of products into two `ℓ¹` terms. -/
private theorem abs_mul_sub_le' (u u' B B' : ℝ) (hB : 0 ≤ B) (hu' : 0 ≤ u') :
    |u * B - u' * B'| ≤ |u - u'| * B + u' * |B - B'| := by
  have e : u * B - u' * B' = (u - u') * B + u' * (B - B') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hu']

/-- `ℓ¹` distance between the step kernels of one instance with the two threshold laws. -/
private theorem l1_moveKernel (F : Finset (Sym2 V) × Finset V) {x : V → ℕ}
    (hx : x ∈ states A p) :
    ∑ y ∈ states A p, |moveKernel A p r (thr (nThr V)) F x y -
      moveKernel A p r (thrRound D (nThr V)) F x y| ≤ (nThr V : ℝ) / 2 ^ D := by
  have hN : 1 ≤ nThr V := by simp [nThr]
  have hn : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  set s : Fin (2 ^ r) → Fin (2 ^ r) → ℕ → (V → ℕ) → ℝ := fun a b k y =>
    (∑ c : V → Bool, if move A p F x a b k c = y then (1 : ℝ) else 0) /
      2 ^ Fintype.card V with hs_def
  have hs0 : ∀ a b k y, 0 ≤ s a b k y := fun a b k y =>
    div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hn.le
  have hs1 : ∀ a b k, ∑ y ∈ states A p, s a b k y = 1 := by
    intro a b k
    rw [hs_def]
    simp only
    rw [← sum_div, sum_comm]
    have e : ∀ c : V → Bool, (∑ y ∈ states A p,
        if move A p F x a b k c = y then (1 : ℝ) else 0) = 1 := fun c => by
      rw [sum_ite_eq, if_pos (move_mem_states hx F _ _ _ _)]
    rw [sum_congr rfl fun c _ => e c, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    exact div_self hn.ne'
  have hdiff : ∀ y, |moveKernel A p r (thr (nThr V)) F x y -
      moveKernel A p r (thrRound D (nThr V)) F x y| ≤
      1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ k ∈ Icc 1 (nThr V),
        |thr (nThr V) k - thrRound D (nThr V) k| * s a b k y) / 4 ^ r) := by
    intro y
    have e : moveKernel A p r (thr (nThr V)) F x y -
        moveKernel A p r (thrRound D (nThr V)) F x y =
        1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ k ∈ Icc 1 (nThr V),
          (thr (nThr V) k - thrRound D (nThr V) k) * s a b k y) / 4 ^ r) := by
      unfold moveKernel
      rw [hs_def]
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos h4]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hs0 a b k y)]
  refine (sum_le_sum fun y _ => hdiff y).trans ?_
  have hswap : ∑ y ∈ states A p, 1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
      ∑ k ∈ Icc 1 (nThr V), |thr (nThr V) k - thrRound D (nThr V) k| * s a b k y) / 4 ^ r) =
      1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
        ∑ k ∈ Icc 1 (nThr V), |thr (nThr V) k - thrRound D (nThr V) k|) / 4 ^ r) := by
    rw [← mul_sum, ← sum_div]
    congr 2
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, hs1, mul_one]
  rw [hswap]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [four_pow]
  have hthr := sum_abs_thr_sub D hN
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [show (2 : ℝ) ^ r * ((2 : ℝ) ^ r * ∑ k ∈ Icc 1 (nThr V),
      |thr (nThr V) k - thrRound D (nThr V) k|) / (2 ^ r * 2 ^ r) =
      ∑ k ∈ Icc 1 (nThr V), |thr (nThr V) k - thrRound D (nThr V) k| by field_simp]
  have e3 : ((nThr V : ℕ) : ℝ) = Fintype.card V + 1 := by simp [nThr]
  rw [e3] at hthr
  have e2 : (2 : ℝ) * (Fintype.card V + 1) / 2 ^ D = 2 * ((Fintype.card V + 1) / 2 ^ D) := by
    ring
  linarith

variable {G β lam A p} in
/-- One-step `ℓ¹` cost of the dyadic implementation, uniformly in the state. -/
theorem l1_kernel_implKernel (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) {x : V → ℕ} (hx : x ∈ states A p) :
    ∑ y ∈ states A p, |kernel G β lam A p r x y - implKernel G β lam A p r D x y| ≤
      2 * (G.edgeFinset.card + 2 * Fintype.card V + 1) / 2 ^ D := by
  have hN : 1 ≤ nThr V := by simp [nThr]
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hE := edgeProb_mem hβ x
  have hV := siteProb_mem p hlam x
  have hE' : ∀ e, 0 ≤ roundDown D (edgeProb G β x e) ∧ roundDown D (edgeProb G β x e) ≤ 1 :=
    fun e => roundDown_mem (hE e)
  have hV' : ∀ v, 0 ≤ roundDown D (siteProb lam p x v) ∧
      roundDown D (siteProb lam p x v) ≤ 1 := fun v => roundDown_mem (hV v)
  set fl : Finset (Sym2 V) × Finset V → ℝ :=
    flagLaw (edgeProb G β x) (siteProb lam p x) with hfl
  set fl' : Finset (Sym2 V) × Finset V → ℝ :=
    flagLaw (fun e => roundDown D (edgeProb G β x e))
      (fun v => roundDown D (siteProb lam p x v)) with hfl'
  set K : Finset (Sym2 V) × Finset V → (V → ℕ) → ℝ :=
    fun F y => moveKernel A p r (thr (nThr V)) F x y with hK
  set K' : Finset (Sym2 V) × Finset V → (V → ℕ) → ℝ :=
    fun F y => moveKernel A p r (thrRound D (nThr V)) F x y with hK'
  have hker : ∀ y, kernel G β lam A p r x y = ∑ F, fl F * K F y := fun y => rfl
  have himpl : ∀ y, implKernel G β lam A p r D x y = ∑ F, fl' F * K' F y := fun y => rfl
  have hK0 : ∀ F y, 0 ≤ K F y := fun F y =>
    moveKernel_nonneg A p r (fun k hk => thr_nonneg (mem_Icc.mp hk).1) F x y
  have hK1 : ∀ F, ∑ y ∈ states A p, K F y = 1 := fun F =>
    sum_moveKernel A p r (sum_thr hN) F hx
  have hfl'0 : ∀ F, 0 ≤ fl' F := fun F => flagLaw_nonneg hE' hV' F
  have hfl'1 : ∑ F, fl' F = 1 := sum_flagLaw _ _
  -- The flag part.
  have hflags : ∑ F, |fl F - fl' F| ≤
      2 * G.edgeFinset.card / 2 ^ D + 2 * Fintype.card V / 2 ^ D := by
    have h1 : ∑ F, |fl F - fl' F| ≤
        ∑ S : Finset (Sym2 V), |bprod (edgeProb G β x) S -
          bprod (fun e => roundDown D (edgeProb G β x e)) S| +
        ∑ T : Finset V, |bprod (siteProb lam p x) T -
          bprod (fun v => roundDown D (siteProb lam p x v)) T| := by
      rw [Fintype.sum_prod_type]
      exact sum_abs_mul_sub_le univ univ (fun S _ => bprod_nonneg hE' S)
        (fun T _ => bprod_nonneg hV T) (sum_bprod _) (sum_bprod _)
    have h2 := sum_abs_bprod_sub hE hE'
    have h3 := sum_abs_bprod_sub hV hV'
    have h4 : ∑ e : Sym2 V, |edgeProb G β x e - roundDown D (edgeProb G β x e)| ≤
        G.edgeFinset.card / 2 ^ D := by
      have ht : ∀ e : Sym2 V, |edgeProb G β x e - roundDown D (edgeProb G β x e)| ≤
          if e ∈ G.edgeFinset then 1 / 2 ^ D else 0 := by
        intro e
        split_ifs with he
        · exact abs_sub_roundDown (hE e).1
        · have h0 : edgeProb G β x e = 0 := by
            unfold edgeProb
            rw [if_neg (fun h => he h.1)]
          rw [h0, roundDown_zero, sub_zero, abs_zero]
      refine (sum_le_sum fun e _ => ht e).trans (le_of_eq ?_)
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring
    have h5 : ∑ v : V, |siteProb lam p x v - roundDown D (siteProb lam p x v)| ≤
        Fintype.card V / 2 ^ D := by
      refine (sum_le_sum fun v _ => abs_sub_roundDown (hV v).1).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    have e1 : (2 : ℝ) * G.edgeFinset.card / 2 ^ D = 2 * (G.edgeFinset.card / 2 ^ D) := by ring
    have e2 : (2 : ℝ) * Fintype.card V / 2 ^ D = 2 * (Fintype.card V / 2 ^ D) := by ring
    rw [e1, e2]
    linarith
  -- The step part.
  have hstep : ∀ F, ∑ y ∈ states A p, |K F y - K' F y| ≤ (nThr V : ℝ) / 2 ^ D :=
    fun F => l1_moveKernel A p r D F hx
  have hmain : ∑ y ∈ states A p, |kernel G β lam A p r x y - implKernel G β lam A p r D x y| ≤
      ∑ F, |fl F - fl' F| + (nThr V : ℝ) / 2 ^ D := by
    calc ∑ y ∈ states A p, |kernel G β lam A p r x y - implKernel G β lam A p r D x y|
        ≤ ∑ y ∈ states A p, ∑ F, (|fl F - fl' F| * K F y + fl' F * |K F y - K' F y|) := by
          refine sum_le_sum fun y _ => ?_
          rw [hker, himpl, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun F _ => ?_)
          exact abs_mul_sub_le' _ _ _ _ (hK0 F y) (hfl'0 F)
      _ = ∑ F, |fl F - fl' F| + ∑ F, fl' F * ∑ y ∈ states A p, |K F y - K' F y| := by
          rw [sum_comm, ← sum_add_distrib]
          refine sum_congr rfl fun F _ => ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hK1, mul_one]
      _ ≤ ∑ F, |fl F - fl' F| + ∑ F, fl' F * ((nThr V : ℝ) / 2 ^ D) := by
          gcongr with F
          · exact hfl'0 F
          · exact hstep F
      _ = ∑ F, |fl F - fl' F| + (nThr V : ℝ) / 2 ^ D := by
          rw [← sum_mul, hfl'1, one_mul]
  refine hmain.trans ?_
  have e3 : ((nThr V : ℕ) : ℝ) = Fintype.card V + 1 := by simp [nThr]
  rw [e3]
  have : (2 : ℝ) * G.edgeFinset.card / 2 ^ D + 2 * Fintype.card V / 2 ^ D +
      (Fintype.card V + 1) / 2 ^ D ≤
      2 * (G.edgeFinset.card + 2 * Fintype.card V + 1) / 2 ^ D := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hD.le
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith
  linarith

end

end Potts.Sampling
