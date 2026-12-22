import Potts.Sampling.Mixing
import Potts.Sampling.Tape

/-! # Interface: the fair-bit sampler for the flag-averaged List Potts law

**Setting.** A finite simple graph `G` with `n` sites and `m` edges, public
lists `A v ⊆ range p` with at most `Q` labels, edge factors `β e ∈ [0,1]`
and blank activities `0 < l₀ ≤ lam v ≤ 1`. The spare condition is
`a ≤ effSpare i + lam i` at every movable site, with `0 < a ≤ 1` (unit
masses). For the residual instances of the blank-pin telescope with a
common activity `λ` and nonnegative effective spares one takes `a = l₀ = λ`
(pinned sites are not movable). Labels are encoded by `r` bits, `p + n ≤ 2^r`.

**Sampler.** `sampler … t w` reads `t · bitsPerStep V r D` fair bits `w`,
splits them into `t` tickets and runs the implemented step `t` times from
the all-blank state. A ticket consists of `D` bits for each of the
`|Sym2 V|` edge flags, the `n` site flags and the threshold, one hold coin,
`2r` label bits and `n` orientation coins.

**Guarantee** (`sampler_l1`). If
`t ≥ (2 · 4^r / a) (n log((Q+1)/l₀) + 2 log(2/ψ))` and
`t (m + 2n + 1) ≤ (ψ/2) 2^D`, the output law is within `ℓ¹` distance `2ψ`
(total variation `ψ`) of the normalized weight on `states A p`
(`sampler_event` for single events). The proof combines
`ℓ¹(implemented, ideal) ≤ t · 2(m+2n+1)/2^D` (kernel perturbation) with
`ℓ¹(ideal, target) ≤ ψ` (spectral gap `a / (2·4^r)` and the warm start
`log(Z/λⁿ) ≤ n log((Q+1)/l₀)`).

`sampler_l1_explicit` fixes `r = ⌈log₂(p+n)⌉`, `t = ⌈(2·4^r/a)(n log((Q+1)/l₀) +
2 log(2/ψ))⌉` and `D = ⌈log₂ ⌈2 t (m+2n+1)/ψ⌉⌉`. Then `4^r ≤ 4 (p+n)²`
(`four_pow_labelBits_le`), `t < 8 (p+n)²/a · (n log((Q+1)/l₀) + 2 log(2/ψ)) + 1`
(`numSteps_lt`) and `2^D ≤ 2 (2t(m+2n+1)/ψ + 1)` (`two_pow_precision_le`), so the
number of steps `t` and the number of fair bits `t · bitsPerStep V r D =
t ((|Sym2 V| + n + 1) D + 2r + n + 1)` are polynomial in `n, p, m, 1/a, log(1/l₀)`
and `log(1/ψ)` (with `|Sym2 V| = n(n+1)/2`).
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut `t · b` fair bits into `t` consecutive blocks of `b` bits. -/
def splitBits (t b : ℕ) : (Fin (t * b) → Bool) ≃ (Fin t → Fin b → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- Decoding a block of `bitsPerStep` fair bits into a ticket (a bijection). -/
def ticketEquiv (V : Type*) [Fintype V] [DecidableEq V] (r D : ℕ) :
    (Fin (bitsPerStep V r D) → Bool) ≃ Ticket V r D :=
  Fintype.equivOfCardEq (by rw [card_ticket]; simp)

section Sampler

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p r D : ℕ)

/-- The `t`-step fair-bit sampler from the all-blank state. -/
def sampler (t : ℕ) (w : Fin (t * bitsPerStep V r D) → Bool) : V → ℕ :=
  run (tstep G β lam A p r D) (blank p) t fun i => ticketEquiv V r D (splitBits t _ w i)

/-- Output law of the sampler. -/
def samplerLaw (t : ℕ) (y : V → ℕ) : ℝ :=
  ((univ.filter fun w => sampler G β lam A p r D t w = y).card : ℝ) /
    2 ^ (t * bitsPerStep V r D)

variable {G β lam A p r D}

theorem sampler_mem (t : ℕ) (w : Fin (t * bitsPerStep V r D) → Bool) :
    sampler G β lam A p r D t w ∈ states A p :=
  run_mem (fun _ hx ω => tstep_mem G β lam A p r D hx ω) blank_mem_states t _

/-- The output law of the sampler is the `t`-th power of the implemented kernel. -/
theorem samplerLaw_eq (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (t : ℕ) (y : V → ℕ) :
    samplerLaw G β lam A p r D t y =
      markovPow (states A p) (implKernel G β lam A p r D) t (blank p) y := by
  set b := bitsPerStep V r D
  let e : (Fin (t * b) → Bool) ≃ (Fin t → Ticket V r D) :=
    (splitBits t b).trans (Equiv.arrowCongr (Equiv.refl _) (ticketEquiv V r D))
  have hcard : (univ.filter fun w => sampler G β lam A p r D t w = y).card =
      (univ.filter fun v : Fin t → Ticket V r D =>
        run (tstep G β lam A p r D) (blank p) t v = y).card := by
    refine card_equiv e fun w => ?_
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hlaw : lawOf (tstep G β lam A p r D) = implKernel G β lam A p r D := by
    funext x z
    exact lawOf_tstep A p r D hβ hlam x z
  have hpow : (2 : ℝ) ^ (t * b) = (Fintype.card (Ticket V r D) : ℝ) ^ t := by
    rw [card_ticket, mul_comm, pow_mul]
    push_cast
    rfl
  unfold samplerLaw
  rw [hcard, hpow, run_law (fun _ hx ω => tstep_mem G β lam A p r D hx ω) blank_mem_states,
    hlaw]

/-- **Main interface.** The `t`-step fair-bit sampler is within `ℓ¹` distance `2ψ`
of the normalized weight. -/
theorem sampler_l1 (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v)
    {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) (hr : p + Fintype.card V ≤ 2 ^ r)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i)
    {ψ : ℝ} (hψ : 0 < ψ) {t : ℕ}
    (ht : 2 * 4 ^ r / a * (Fintype.card V * Real.log ((Q + 1) / l₀) +
      2 * Real.log (2 / ψ)) ≤ t)
    (hD : (t : ℝ) * (G.edgeFinset.card + 2 * Fintype.card V + 1) ≤ ψ / 2 * 2 ^ D) :
    ∑ y ∈ states A p, |samplerLaw G β lam A p r D t y -
      weight G β lam A p y / ∑ z ∈ states A p, weight G β lam A p z| ≤ 2 * ψ := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  set S := states A p
  set U := supp G β lam A p
  set P := kernel G β lam A p r
  set C : ℝ := G.edgeFinset.card + 2 * Fintype.card V + 1
  have hx₀ : (blank p : V → ℕ) ∈ U := blank_mem_supp hA hβ hlam
  have hx₀S : (blank p : V → ℕ) ∈ S := supp_subset hx₀
  -- implementation cost
  have himpl : ∑ y ∈ S, |samplerLaw G β lam A p r D t y - markovPow S P t (blank p) y| ≤ ψ := by
    rw [sum_congr rfl fun y _ => by rw [samplerLaw_eq hβ hlam' t y]]
    have h := l1_markovPow_le (implKernel_stoch A p r D hβ hlam')
      (kernel_stoch G β lam A p r hβ hlam') (ε := 2 * C / 2 ^ D)
      (fun x hx => (sum_congr rfl fun y _ => abs_sub_comm _ _).trans_le
        (l1_kernel_implKernel (r := r) (D := D) hβ hlam' hx)) hx₀S t
    refine h.trans ?_
    have h2 : (0 : ℝ) < 2 ^ D := by positivity
    rw [mul_div_assoc', div_le_iff₀ h2]
    linarith
  -- ideal chain
  have hZ : ∑ z ∈ S, weight G β lam A p z = ∑ z ∈ U, weight G β lam A p z :=
    (sum_supp_weight_eq hβ hlam').symm
  have hideal : ∑ y ∈ S, |markovPow S P t (blank p) y -
      weight G β lam A p y / ∑ z ∈ S, weight G β lam A p z| ≤ ψ := by
    have h := ideal_l1 hA hβ hlam hr hl₀ hl hQ ha ha1 hs (η := ψ / 2) (by positivity) (t := t)
      (by rwa [one_div_div])
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h
    refine le_of_eq_of_le ?_ h
    rw [hZ]
    have hres : ∀ y ∈ S, markovPow S P t (blank p) y =
        if y ∈ U then markovPow U P t (blank p) y else 0 := fun y hy =>
      markovPow_restrict supp_subset
        (fun x hx z hz hz' => kernel_eq_zero G β lam A p r hA hβ hlam' hr hx hz hz') hx₀ t hy
    have hUS : U ⊆ S := supp_subset
    have hsub : ∑ y ∈ U, |markovPow S P t (blank p) y -
        weight G β lam A p y / ∑ z ∈ U, weight G β lam A p z| =
        ∑ y ∈ S, |markovPow S P t (blank p) y -
          weight G β lam A p y / ∑ z ∈ U, weight G β lam A p z| := by
      refine sum_subset hUS fun y hy hy' => ?_
      rw [hres y hy, if_neg hy']
      have hw0 : weight G β lam A p y = 0 := by
        by_contra h0
        exact hy' (mem_filter.mpr ⟨hy, lt_of_le_of_ne (weight_nonneg G β lam A p hβ hlam' y)
          (Ne.symm h0)⟩)
      simp [hw0]
    rw [← hsub]
    refine sum_congr rfl fun y hy => ?_
    rw [hres y (hUS hy), if_pos hy]
  calc ∑ y ∈ S, |samplerLaw G β lam A p r D t y -
        weight G β lam A p y / ∑ z ∈ S, weight G β lam A p z|
      ≤ ∑ y ∈ S, (|samplerLaw G β lam A p r D t y - markovPow S P t (blank p) y| +
          |markovPow S P t (blank p) y -
            weight G β lam A p y / ∑ z ∈ S, weight G β lam A p z|) :=
        sum_le_sum fun y _ => abs_sub_le _ _ _
    _ ≤ ψ + ψ := by rw [sum_add_distrib]; exact add_le_add himpl hideal
    _ = 2 * ψ := by ring

/-- A signed measure of total mass zero and total variation at most `2ψ` gives every
`[0,1]`-valued function a mean of absolute value at most `ψ`. -/
theorem abs_sum_mul_le_of_l1 {α : Type*} (S : Finset α) {d g : α → ℝ} {ψ : ℝ}
    (hd : ∑ y ∈ S, d y = 0) (hl1 : ∑ y ∈ S, |d y| ≤ 2 * ψ) (hg : ∀ y ∈ S, 0 ≤ g y ∧ g y ≤ 1) :
    |∑ y ∈ S, d y * g y| ≤ ψ := by
  have e : ∑ y ∈ S, d y * g y = ∑ y ∈ S, d y * (g y - 1 / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ y ∈ S, |d y * (g y - 1 / 2)| ≤ |d y| * (1 / 2) := by
    intro y hy
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [(hg y hy).1, (hg y hy).2]
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  linarith

/-- Event form of the main interface: every event has probability within `ψ`. -/
theorem sampler_event (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v)
    {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) (hr : p + Fintype.card V ≤ 2 ^ r)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i)
    {ψ : ℝ} (hψ : 0 < ψ) {t : ℕ}
    (ht : 2 * 4 ^ r / a * (Fintype.card V * Real.log ((Q + 1) / l₀) +
      2 * Real.log (2 / ψ)) ≤ t)
    (hD : (t : ℝ) * (G.edgeFinset.card + 2 * Fintype.card V + 1) ≤ ψ / 2 * 2 ^ D)
    (E : (V → ℕ) → Prop) [DecidablePred E] :
    |((univ.filter fun w => E (sampler G β lam A p r D t w)).card : ℝ) /
        2 ^ (t * bitsPerStep V r D) -
      (∑ y ∈ states A p, if E y then weight G β lam A p y else 0) /
        ∑ z ∈ states A p, weight G β lam A p z| ≤ ψ := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  have hl1 := sampler_l1 (D := D) hA hβ hlam hl₀ hl hQ hr ha ha1 hs hψ ht hD
  set S := states A p
  set B := t * bitsPerStep V r D
  set f := sampler G β lam A p r D t
  have hmaps : Set.MapsTo f ↑(univ : Finset (Fin B → Bool)) ↑S :=
    fun w _ => sampler_mem t w
  have hZ : 0 < ∑ z ∈ S, weight G β lam A p z := by
    rw [← sum_supp_weight_eq hβ hlam']
    exact sum_pos (fun x hx => (mem_filter.mp hx).2) ⟨_, blank_mem_supp hA hβ hlam⟩
  have hB : (0 : ℝ) < 2 ^ B := by positivity
  -- the event probability as a sum over states
  have hev : ((univ.filter fun w => E (f w)).card : ℝ) / 2 ^ B =
      ∑ y ∈ S, samplerLaw G β lam A p r D t y * (if E y then 1 else 0) := by
    rw [card_eq_sum_card_fiberwise (fun w hw => hmaps (mem_coe.mpr (mem_univ w)))]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    unfold samplerLaw
    by_cases hy : E y
    · rw [if_pos hy, mul_one, filter_filter]
      congr 3
      ext w
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        change E (sampler G β lam A p r D t w)
        rw [h]
        exact hy
    · rw [if_neg hy, mul_zero]
      have : (univ.filter fun w => E (f w)).filter (fun w => f w = y) = ∅ := by
        ext w
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro h h'
        exact hy (h' ▸ h)
      rw [this, card_empty]
      simp
  have htarget : (∑ y ∈ S, if E y then weight G β lam A p y else 0) /
      ∑ z ∈ S, weight G β lam A p z =
      ∑ y ∈ S, weight G β lam A p y / (∑ z ∈ S, weight G β lam A p z) *
        (if E y then 1 else 0) := by
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hsum1 : ∑ y ∈ S, samplerLaw G β lam A p r D t y = 1 := by
    unfold samplerLaw
    rw [← sum_div, div_eq_one_iff_eq hB.ne']
    have h := card_eq_sum_card_fiberwise (s := univ) (t := S) hmaps
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h.symm
  have hsum2 : ∑ y ∈ S, weight G β lam A p y / ∑ z ∈ S, weight G β lam A p z = 1 := by
    rw [← sum_div, div_self hZ.ne']
  rw [hev, htarget, ← sum_sub_distrib]
  simp only [← sub_mul]
  refine abs_sum_mul_le_of_l1 S ?_ hl1 fun y _ => by split_ifs <;> norm_num
  rw [sum_sub_distrib, hsum1, hsum2, sub_self]

end Sampler

/-! ### Explicit parameters -/

/-- Label bits: `⌈log₂ (p + n)⌉`. -/
def labelBits (p n : ℕ) : ℕ := Nat.clog 2 (p + n)

/-- The number of steps. -/
def numSteps (n Q r : ℕ) (a l₀ ψ : ℝ) : ℕ :=
  ⌈2 * 4 ^ r / a * (n * Real.log ((Q + 1) / l₀) + 2 * Real.log (2 / ψ))⌉₊

/-- The dyadic precision. -/
def precision (t m n : ℕ) (ψ : ℝ) : ℕ :=
  Nat.clog 2 ⌈2 * t * ((m : ℝ) + 2 * n + 1) / ψ⌉₊

theorem le_two_pow_labelBits (p n : ℕ) : p + n ≤ 2 ^ labelBits p n :=
  Nat.le_pow_clog (by norm_num) _

theorem two_pow_labelBits_le {p n : ℕ} (h : 1 ≤ p + n) : 2 ^ labelBits p n ≤ 2 * (p + n) := by
  unfold labelBits
  rcases h.eq_or_lt with h1 | h1
  · rw [← h1]
    simp
  · have hpos : 0 < Nat.clog 2 (p + n) := Nat.clog_pos (by norm_num) h1
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have e : 2 ^ Nat.clog 2 (p + n) = 2 * 2 ^ (Nat.clog 2 (p + n)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
    omega

theorem precision_spec (t m n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    (t : ℝ) * (m + 2 * n + 1) ≤ ψ / 2 * 2 ^ precision t m n ψ := by
  unfold precision
  set X : ℝ := 2 * t * ((m : ℝ) + 2 * n + 1) / ψ
  have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h2 : (⌈X⌉₊ : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈X⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  push_cast at h2
  have h3 : (t : ℝ) * (m + 2 * n + 1) = ψ / 2 * X := by
    simp only [X]
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-- The selection constant `M = 4^r` is at most `4 (p+n)²`. -/
theorem four_pow_labelBits_le {p n : ℕ} (h : 1 ≤ p + n) :
    4 ^ labelBits p n ≤ 4 * (p + n) ^ 2 := by
  have h2 := two_pow_labelBits_le h
  calc 4 ^ labelBits p n = (2 ^ labelBits p n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2 * (p + n)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (p + n) ^ 2 := by ring

/-- The number of steps exceeds its real-valued bound by less than one. -/
theorem numSteps_lt {n Q r : ℕ} {a l₀ ψ : ℝ} (ha : 0 < a) (hl₀ : 0 < l₀) (hl₁ : l₀ ≤ 1)
    (hψ : 0 < ψ) (hψ1 : ψ ≤ 2) :
    (numSteps n Q r a l₀ ψ : ℝ) <
      2 * 4 ^ r / a * (n * Real.log ((Q + 1) / l₀) + 2 * Real.log (2 / ψ)) + 1 := by
  unfold numSteps
  refine Nat.ceil_lt_add_one ?_
  have h1 : 0 ≤ Real.log ((Q + 1) / l₀) := Real.log_nonneg (by
    rw [le_div_iff₀ hl₀]
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    linarith)
  have h2 : 0 ≤ Real.log (2 / ψ) := Real.log_nonneg (by rw [le_div_iff₀ hψ]; linarith)
  positivity

/-- The precision is logarithmic: `2^D ≤ 2 (2 t (m+2n+1)/ψ + 1)`. -/
theorem two_pow_precision_le (t m n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    (2 : ℝ) ^ precision t m n ψ ≤ 2 * (2 * t * ((m : ℝ) + 2 * n + 1) / ψ + 1) := by
  unfold precision
  set X : ℝ := 2 * t * ((m : ℝ) + 2 * n + 1) / ψ
  have hX : 0 ≤ X := by positivity
  have hk : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX
  rcases Nat.lt_or_ge 1 ⌈X⌉₊ with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have hpos : 0 < Nat.clog 2 ⌈X⌉₊ := Nat.clog_pos (by norm_num) h1
    have e : 2 ^ Nat.clog 2 ⌈X⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈X⌉₊).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
    have h3 : 2 ^ Nat.clog 2 ⌈X⌉₊ ≤ 2 * ⌈X⌉₊ := by omega
    have h4 : ((2 ^ Nat.clog 2 ⌈X⌉₊ : ℕ) : ℝ) ≤ 2 * (⌈X⌉₊ : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  · have h0 : Nat.clog 2 ⌈X⌉₊ = 0 := Nat.clog_of_right_le_one h1 2
    rw [h0, pow_zero]
    linarith

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

/-- The main interface with explicit parameters. -/
theorem sampler_l1_explicit (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v)
    {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i) {ψ : ℝ} (hψ : 0 < ψ) :
    let r := labelBits p (Fintype.card V)
    let t := numSteps (Fintype.card V) Q r a l₀ ψ
    let D := precision t G.edgeFinset.card (Fintype.card V) ψ
    ∑ y ∈ states A p, |samplerLaw G β lam A p r D t y -
      weight G β lam A p y / ∑ z ∈ states A p, weight G β lam A p z| ≤ 2 * ψ := by
  intro r t D
  exact sampler_l1 hA hβ hlam hl₀ hl hQ (le_two_pow_labelBits _ _) ha ha1 hs hψ
    (Nat.le_ceil _) (precision_spec _ _ _ hψ)

end

end Potts.Sampling
