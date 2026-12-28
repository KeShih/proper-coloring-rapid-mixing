import Proofs.EstTail

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-!
# Est: domination of finite-tape draws by ideal distributions

A `Draw` run on `List.ofFn u` for a uniform `u : Tape N` is compared with an ideal, finitely
supported distribution in which `toss` is a fair coin, `bits k` is uniform on `[0, 2^k)` and
`flag p` is an exact Bernoulli(`clampR p`).  On a finite tape every outcome is at most as likely
as in the ideal process; the deficit is the probability of running out of bits.

* Part A: `FDist`, `FDist.mass`, `dirac`, `bind`, `coin`, `bern`, `unif` and their masses;
* Part B: `Seq d` (the outcome of a successful run is determined by the consumed prefix), closed
  under `pure`, `>>=`, `filterM`, `mapM`, `foldlM`, `select`, and holding for `toss`, `bits`,
  `flag`;
* Part C: `prN N d S` and `Dom d D` (`prN N d S ≤ D.mass S` for all `N`, `S`), with `dom_bind`
  and the list combinators.

The key step `do_dom_bind` partitions a successful run of `d >>= f` by the length `k` of the
prefix consumed by `d` and its outcome `a`, factors the tape as prefix × suffix
(`do_lc_split`), and uses that the events "the first `k` bits are an accepting prefix for `a`"
are disjoint in `k` (`do_sum_acc_le`).
-/

/-! ### Part A: finitely supported distributions. -/

/-- A finitely supported, nonnegative weight function (not necessarily normalized). -/
structure FDist (α : Type) where
  supp : Finset α
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  zero_of_notMem : ∀ a, a ∉ supp → w a = 0

/-- Clamp a real number to `[0, 1]`. -/
def clampR (q : ℝ) : ℝ := max 0 (min 1 q)

theorem do_clampR_nonneg (q : ℝ) : 0 ≤ clampR q := le_max_left _ _

theorem do_clampR_le_one (q : ℝ) : clampR q ≤ 1 := max_le zero_le_one (min_le_left _ _)

namespace FDist

/-- The mass of the event `S`. -/
def mass {α : Type} (D : FDist α) (S : α → Prop) : ℝ := ∑ a ∈ D.supp.filter S, D.w a

/-- The point mass at `a`. -/
def dirac {α : Type} (a : α) : FDist α where
  supp := {a}
  w b := if b = a then 1 else 0
  nonneg b := by
    by_cases h : b = a
    · rw [if_pos h]; exact zero_le_one
    · rw [if_neg h]
  zero_of_notMem b hb := by
    rw [Finset.mem_singleton] at hb
    rw [if_neg hb]

/-- Sequential composition: draw `a` from `D`, then from `f a`. -/
def bind {α β : Type} (D : FDist α) (f : α → FDist β) : FDist β where
  supp := D.supp.biUnion (fun a => (f a).supp)
  w b := ∑ a ∈ D.supp, D.w a * (f a).w b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg a) ((f a).nonneg b)
  zero_of_notMem b hb := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have h : b ∉ (f a).supp := fun h => hb (Finset.mem_biUnion.mpr ⟨a, ha, h⟩)
    rw [(f a).zero_of_notMem b h, mul_zero]

/-- A fair coin. -/
def coin : FDist Bool where
  supp := Finset.univ
  w _ := 1 / 2
  nonneg _ := by norm_num
  zero_of_notMem b hb := absurd (Finset.mem_univ b) hb

/-- An exact Bernoulli(`clampR q`) coin. -/
def bern (q : ℝ) : FDist Bool where
  supp := Finset.univ
  w b := cond b (clampR q) (1 - clampR q)
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr (do_clampR_le_one q)
    · exact do_clampR_nonneg q
  zero_of_notMem b hb := absurd (Finset.mem_univ b) hb

/-- The uniform distribution on `[0, 2^k)`. -/
def unif (k : ℕ) : FDist ℕ where
  supp := Finset.range (2 ^ k)
  w n := if n < 2 ^ k then 1 / 2 ^ k else 0
  nonneg n := by
    by_cases h : n < 2 ^ k
    · rw [if_pos h]; positivity
    · rw [if_neg h]
  zero_of_notMem n hn := by
    rw [Finset.mem_range] at hn
    rw [if_neg hn]

/-- The mass of an event, computed over any finite superset of the support. -/
theorem mass_eq {α : Type} (D : FDist α) (S : α → Prop) {T : Finset α} (hT : D.supp ⊆ T) :
    D.mass S = ∑ a ∈ T, if S a then D.w a else 0 := by
  unfold FDist.mass
  rw [Finset.sum_filter]
  refine Finset.sum_subset hT ?_
  intro a _ ha
  rw [D.zero_of_notMem a ha, ite_self]

theorem mass_eq_univ {α : Type} [Fintype α] (D : FDist α) (S : α → Prop) :
    D.mass S = ∑ a, if S a then D.w a else 0 :=
  D.mass_eq S (Finset.subset_univ _)

theorem mass_nonneg {α : Type} (D : FDist α) (S : α → Prop) : 0 ≤ D.mass S :=
  Finset.sum_nonneg fun a _ => D.nonneg a

theorem mass_mono {α : Type} (D : FDist α) {S S' : α → Prop} (h : ∀ a, S a → S' a) :
    D.mass S ≤ D.mass S' := by
  unfold FDist.mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => D.nonneg a)
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.2⟩

theorem mass_true {α : Type} (D : FDist α) : D.mass (fun _ => True) = ∑ a ∈ D.supp, D.w a := by
  rw [D.mass_eq _ (subset_refl _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos trivial]

theorem mass_dirac {α : Type} (a : α) (S : α → Prop) :
    (dirac a).mass S = if S a then 1 else 0 := by
  rw [(dirac a).mass_eq S (subset_refl _)]
  change (∑ b ∈ ({a} : Finset α), if S b then (if b = a then (1:ℝ) else 0) else 0) = _
  rw [Finset.sum_singleton, if_pos rfl]

/-- The mass of a singleton is the weight. -/
theorem mass_eq_w {α : Type} (D : FDist α) (a : α) : D.mass (fun b => b = a) = D.w a := by
  rw [D.mass_eq _ (subset_refl _)]
  by_cases ha : a ∈ D.supp
  · rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb]
    · intro h
      exact absurd ha h
  · rw [D.zero_of_notMem a ha]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [if_neg hba]

theorem mass_bind {α β : Type} (D : FDist α) (f : α → FDist β) (S : β → Prop) :
    (D.bind f).mass S = ∑ a ∈ D.supp, D.w a * (f a).mass S := by
  rw [(D.bind f).mass_eq S (subset_refl _)]
  change (∑ b ∈ D.supp.biUnion (fun a => (f a).supp),
      if S b then ∑ a ∈ D.supp, D.w a * (f a).w b else 0) = _
  have h1 : ∀ b, (if S b then ∑ a ∈ D.supp, D.w a * (f a).w b else 0)
      = ∑ a ∈ D.supp, D.w a * (if S b then (f a).w b else 0) := by
    intro b
    by_cases hb : S b
    · simp only [if_pos hb]
    · simp only [if_neg hb, mul_zero, Finset.sum_const_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum, (f a).mass_eq S (T := D.supp.biUnion (fun a => (f a).supp))]
  intro b hb
  exact Finset.mem_biUnion.mpr ⟨a, ha, hb⟩

theorem mass_coin (S : Bool → Prop) :
    coin.mass S = (if S true then 1 / 2 else 0) + (if S false then 1 / 2 else 0) := by
  rw [coin.mass_eq_univ S, Fintype.sum_bool]
  rfl

theorem mass_bern (q : ℝ) (S : Bool → Prop) :
    (bern q).mass S = (if S true then clampR q else 0) + (if S false then 1 - clampR q else 0) := by
  rw [(bern q).mass_eq_univ S, Fintype.sum_bool]
  rfl

theorem mass_unif (k : ℕ) (S : ℕ → Prop) :
    (unif k).mass S = ∑ j ∈ Finset.range (2 ^ k), if S j then 1 / 2 ^ k else 0 := by
  rw [(unif k).mass_eq S (subset_refl _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  change (if S j then (if j < 2 ^ k then (1:ℝ) / 2 ^ k else 0) else 0) = _
  rw [if_pos hj]

end FDist

/-! ### Counting tools for the uniform tape. -/

/-- `chance` as an average of indicators. -/
theorem do_chance_sum {N : ℕ} (P : Tape N → Prop) :
    chance P = (∑ u : Tape N, if P u then (1:ℝ) else 0) / 2 ^ N := by
  unfold Bit.chance
  rw [Finset.sum_boole]

theorem do_chance_const (N : ℕ) (c : Prop) :
    chance (fun _ : Tape N => c) = if c then 1 else 0 := by
  rw [do_chance_sum, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases hc : c
  · simp only [hc, if_true]
    push_cast
    field_simp
  · simp only [hc, if_false]
    simp

/-- The probability that the list read off a uniform tape of length `N` satisfies `Q`. -/
def do_lc (N : ℕ) (Q : Bits → Prop) : ℝ := chance (fun u : Tape N => Q (List.ofFn u))

theorem do_lc_congr {N : ℕ} {P Q : Bits → Prop} (h : ∀ l, P l ↔ Q l) : do_lc N P = do_lc N Q := by
  have : P = Q := funext fun l => propext (h l)
  rw [this]

theorem do_lc_const (N : ℕ) (c : Prop) : do_lc N (fun _ => c) = if c then 1 else 0 :=
  do_chance_const N c

theorem do_lc_nonneg (N : ℕ) (Q : Bits → Prop) : 0 ≤ do_lc N Q := chance_nonneg _

theorem do_lc_le_one (N : ℕ) (Q : Bits → Prop) : do_lc N Q ≤ 1 := chance_le_one _

theorem do_lc_mono {N : ℕ} {P Q : Bits → Prop} (h : ∀ l, P l → Q l) : do_lc N P ≤ do_lc N Q :=
  chance_mono fun _ hu => h _ hu

theorem do_lc_zero (Q : Bits → Prop) : do_lc 0 Q = if Q [] then 1 else 0 := by
  unfold do_lc
  have h : (fun u : Tape 0 => Q (List.ofFn u)) = fun _ => Q [] := by
    funext _
    rw [List.ofFn_zero]
  rw [h, do_chance_const]

/-- Splitting off the first bit of the tape. -/
theorem do_lc_succ (n : ℕ) (Q : Bits → Prop) :
    do_lc (n + 1) Q = (do_lc n (fun l => Q (true :: l)) + do_lc n (fun l => Q (false :: l))) / 2 := by
  unfold do_lc
  rw [do_chance_sum, do_chance_sum, do_chance_sum]
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have h : ∀ (b : Bool) (t : Tape n),
      List.ofFn ((Fin.consEquiv (fun _ => Bool)) (b, t)) = b :: List.ofFn t := by
    intro b t
    have : (Fin.consEquiv (fun _ => Bool)) (b, t) = Fin.cons b t := by
      funext i
      rw [Fin.consEquiv_apply]
    rw [this, List.ofFn_cons]
  simp only [h]
  rw [pow_succ]
  field_simp

/-- Independence of a prefix and the rest of the tape. -/
theorem do_lc_append (k m : ℕ) (P Q : Bits → Prop) :
    do_lc (k + m) (fun l => P (l.take k) ∧ Q (l.drop k)) = do_lc k P * do_lc m Q := by
  unfold do_lc
  rw [do_chance_sum, do_chance_sum, do_chance_sum]
  rw [← (Fin.appendEquiv k m).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (s : Tape k) (t : Tape m),
      List.ofFn ((Fin.appendEquiv k m) (s, t)) = List.ofFn s ++ List.ofFn t := by
    intro s t
    have : (Fin.appendEquiv k m) (s, t) = Fin.append s t := by
      funext i
      rw [Fin.appendEquiv_apply]
    rw [this, List.ofFn_fin_append]
  simp only [h, List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]
  have h2 : ∀ (s : Tape k) (t : Tape m),
      (if P (List.ofFn s) ∧ Q (List.ofFn t) then (1:ℝ) else 0)
        = (if P (List.ofFn s) then (1:ℝ) else 0) * (if Q (List.ofFn t) then (1:ℝ) else 0) := by
    intro s t
    by_cases hP : P (List.ofFn s) <;> by_cases hQ : Q (List.ofFn t) <;> simp [hP, hQ]
  simp only [h2]
  rw [← Finset.sum_mul_sum, pow_add]
  field_simp

/-- The prefix/suffix product formula on a tape of length `N ≥ k`. -/
theorem do_lc_split {N k : ℕ} (hk : k ≤ N) (P Q : Bits → Prop) :
    do_lc N (fun l => P (l.take k) ∧ Q (l.drop k))
      = do_lc N (fun l => P (l.take k)) * do_lc (N - k) Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, do_lc_append]
  have h2 := do_lc_append k m P (fun _ => True)
  simp only [and_true] at h2
  rw [h2, do_lc_const, if_pos trivial, mul_one]

/-- A sum of chances of pairwise disjoint events, each contained in `Q`, is at most `chance Q`. -/
theorem do_sum_chance_le {ι : Type} {N : ℕ} (I : Finset ι) (P : ι → Tape N → Prop)
    (Q : Tape N → Prop) (hdisj : ∀ i ∈ I, ∀ j ∈ I, ∀ u, P i u → P j u → i = j)
    (hQ : ∀ i ∈ I, ∀ u, P i u → Q u) :
    ∑ i ∈ I, chance (P i) ≤ chance Q := by
  simp only [do_chance_sum, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hq : Q u
  · rw [if_pos hq, Finset.sum_boole]
    have hc : (I.filter fun i => P i u).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      exact hdisj a ha.1 b hb.1 u ha.2 hb.2
    exact_mod_cast hc
  · rw [if_neg hq]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [if_neg]
    intro h
    exact hq (hQ i hi u h)

/-! ### Part B: sequential draws. -/

/-- A successful run consumes a prefix `s` of the tape, and that prefix alone determines the
outcome, whatever follows it. -/
def Seq {α : Type} (d : Draw α) : Prop :=
  ∀ w a r, d.run w = some (a, r) → ∃ s, w = s ++ r ∧ ∀ t, d.run (s ++ t) = some (a, t)

theorem do_run_pure {α : Type} (a : α) (w : Bits) : (pure a : Draw α).run w = some (a, w) := rfl

theorem do_run_bind_of_some {α β : Type} {d : Draw α} (f : α → Draw β) {w : Bits} {a : α}
    {r : Bits} (h : d.run w = some (a, r)) : (d >>= f).run w = (f a).run r := by
  change (d.run w).bind (fun p => (f p.1).run p.2) = _
  rw [h]
  rfl

theorem seq_pure {α : Type} (a : α) : Seq (pure a : Draw α) := by
  intro w b r h
  rw [do_run_pure] at h
  have h' := Option.some.inj h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨[], rfl, fun t => rfl⟩

theorem seq_bind {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d) (hf : ∀ a, Seq (f a)) :
    Seq (d >>= f) := by
  intro w b r h
  obtain ⟨a, w1, h1, h2⟩ := bind_run_some d f h
  obtain ⟨s1, hw, hs1⟩ := hd w a w1 h1
  obtain ⟨s2, hw1, hs2⟩ := hf a w1 b r h2
  refine ⟨s1 ++ s2, by rw [hw, hw1, List.append_assoc], fun t => ?_⟩
  rw [List.append_assoc, do_run_bind_of_some f (hs1 (s2 ++ t)), hs2 t]

theorem seq_toss : Seq toss := by
  intro w a r h
  cases w with
  | nil => exact absurd h (by simp [StateT.run, toss])
  | cons b bs =>
    change some (b, bs) = some (a, r) at h
    have h' := Option.some.inj h
    rw [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨[b], rfl, fun t => rfl⟩

theorem do_bits_succ (k : ℕ) :
    bits (k + 1) = (toss >>= fun b => bits k >>= fun j => pure (b.toNat * 2 ^ k + j)) := rfl

theorem seq_bits (k : ℕ) : Seq (bits k) := by
  induction k with
  | zero => exact seq_pure 0
  | succ k ih =>
    rw [do_bits_succ]
    exact seq_bind seq_toss fun b => seq_bind ih fun j => seq_pure _

theorem do_flagAux_le {p : ℚ} (hp : p ≤ 0) (t : Bits) : flagAux t p = some (false, t) := by
  cases t with
  | nil => rw [flagAux.eq_1, if_pos hp]
  | cons b bs => rw [flagAux.eq_2, if_pos hp]

theorem do_flagAux_ge {p : ℚ} (hp : 1 ≤ p) (t : Bits) : flagAux t p = some (true, t) := by
  have hp0 : ¬ p ≤ 0 := by intro h; linarith
  cases t with
  | nil => rw [flagAux.eq_1, if_neg hp0, if_pos hp]
  | cons b bs => rw [flagAux.eq_2, if_neg hp0, if_pos hp]

theorem do_flagAux_cons {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) (bs : Bits) :
    flagAux (b :: bs) p = flagAux bs (2 * p - (b.toNat : ℚ)) := by
  rw [flagAux.eq_2, if_neg (not_le.mpr hp0), if_neg (not_le.mpr hp1)]

theorem do_flagAux_seq (w : Bits) : ∀ (p : ℚ) (a : Bool) (r : Bits), flagAux w p = some (a, r) →
    ∃ s, w = s ++ r ∧ ∀ t, flagAux (s ++ t) p = some (a, t) := by
  induction w with
  | nil =>
    intro p a r h
    by_cases hp0 : p ≤ 0
    · rw [do_flagAux_le hp0] at h
      have h' := Option.some.inj h
      rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨[], rfl, fun t => do_flagAux_le hp0 t⟩
    · by_cases hp1 : 1 ≤ p
      · rw [do_flagAux_ge hp1] at h
        have h' := Option.some.inj h
        rw [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨[], rfl, fun t => do_flagAux_ge hp1 t⟩
      · rw [flagAux.eq_1, if_neg hp0, if_neg hp1] at h
        exact absurd h (by simp)
  | cons b bs ih =>
    intro p a r h
    by_cases hp0 : p ≤ 0
    · rw [do_flagAux_le hp0] at h
      have h' := Option.some.inj h
      rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨[], rfl, fun t => do_flagAux_le hp0 t⟩
    · by_cases hp1 : 1 ≤ p
      · rw [do_flagAux_ge hp1] at h
        have h' := Option.some.inj h
        rw [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨[], rfl, fun t => do_flagAux_ge hp1 t⟩
      · have hlt0 : 0 < p := lt_of_not_ge hp0
        have hlt1 : p < 1 := lt_of_not_ge hp1
        rw [do_flagAux_cons hlt0 hlt1] at h
        obtain ⟨s, hs, hst⟩ := ih _ a r h
        refine ⟨b :: s, by rw [hs, List.cons_append], fun t => ?_⟩
        rw [List.cons_append, do_flagAux_cons hlt0 hlt1]
        exact hst t

theorem seq_flag (p : ℚ) : Seq (flag p) := by
  intro w a r h
  exact do_flagAux_seq w p a r h

/-- The accumulator of `List.filterAuxM` can be appended afterwards. -/
theorem do_filterAuxM_acc {α : Type} (p : α → Draw Bool) (xs : List α) :
    ∀ acc : List α, List.filterAuxM p xs acc
      = (List.filterAuxM p xs [] >>= fun ys => pure (ys ++ acc)) := by
  induction xs with
  | nil =>
    intro acc
    rw [List.filterAuxM.eq_1, List.filterAuxM.eq_1, pure_bind, List.nil_append]
  | cons x xs ih =>
    intro acc
    rw [List.filterAuxM.eq_2, List.filterAuxM.eq_2, bind_assoc]
    refine congrArg (fun g => p x >>= g) (funext fun b => ?_)
    rw [ih, ih (bif b then [x] else []), bind_assoc]
    refine congrArg (fun g => List.filterAuxM p xs [] >>= g) (funext fun ys => ?_)
    rw [pure_bind]
    cases b <;> simp

theorem do_filterM_nil {α : Type} (p : α → Draw Bool) :
    ([] : List α).filterM p = pure [] := by
  change (List.filterAuxM p [] [] >>= fun ys => pure ys.reverse) = _
  rw [List.filterAuxM.eq_1, pure_bind, List.reverse_nil]

theorem do_filterM_cons {α : Type} (p : α → Draw Bool) (x : α) (xs : List α) :
    (x :: xs).filterM p
      = (p x >>= fun b => xs.filterM p >>= fun ys => pure (bif b then x :: ys else ys)) := by
  change (List.filterAuxM p (x :: xs) [] >>= fun ys => pure ys.reverse)
    = (p x >>= fun b => (List.filterAuxM p xs [] >>= fun ys => pure ys.reverse)
        >>= fun ys => pure (bif b then x :: ys else ys))
  rw [List.filterAuxM.eq_2, bind_assoc]
  refine congrArg (fun g => p x >>= g) (funext fun b => ?_)
  rw [do_filterAuxM_acc, bind_assoc, bind_assoc]
  refine congrArg (fun g => List.filterAuxM p xs [] >>= g) (funext fun ys => ?_)
  rw [pure_bind, pure_bind]
  cases b <;> simp

theorem seq_filterM {α : Type} (xs : List α) (p : α → Draw Bool) (hp : ∀ x, Seq (p x)) :
    Seq (xs.filterM p) := by
  induction xs with
  | nil =>
    rw [do_filterM_nil]
    exact seq_pure _
  | cons x xs ih =>
    rw [do_filterM_cons]
    exact seq_bind (hp x) fun b => seq_bind ih fun ys => seq_pure _

theorem seq_mapM {α β : Type} (xs : List α) (f : α → Draw β) (hf : ∀ x, Seq (f x)) :
    Seq (xs.mapM f) := by
  induction xs with
  | nil =>
    rw [List.mapM_nil]
    exact seq_pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact seq_bind (hf x) fun b => seq_bind ih fun bs => seq_pure _

theorem seq_foldlM {α β : Type} (xs : List α) (f : β → α → Draw β) (hf : ∀ b x, Seq (f b x))
    (b₀ : β) : Seq (xs.foldlM f b₀) := by
  induction xs generalizing b₀ with
  | nil =>
    rw [List.foldlM_nil]
    exact seq_pure _
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact seq_bind (hf b₀ x) fun b => ih b

theorem do_select_eq {α : Type} (xs : List α) (p : α → Draw Bool) :
    select xs p = (xs.filterM p >>= fun ys => pure ys.toFinset) := rfl

theorem seq_select {α : Type} (xs : List α) (p : α → Draw Bool) (hp : ∀ x, Seq (p x)) :
    Seq (select xs p) := by
  rw [do_select_eq]
  exact seq_bind (seq_filterM xs p hp) fun ys => seq_pure _

/-! ### Part C: success probability and domination. -/

/-- Probability that `d` succeeds on a uniform tape of length `N` with an outcome in `S`. -/
def prN {α : Type} (N : ℕ) (d : Draw α) (S : α → Prop) : ℝ :=
  chance (fun u : Tape N => ∃ a r, d.run (List.ofFn u) = some (a, r) ∧ S a)

/-- `d` is dominated by `D`: on every tape length and for every event, success with an outcome in
the event is at most as likely as under `D`. -/
def Dom {α : Type} (d : Draw α) (D : FDist α) : Prop := ∀ N (S : α → Prop), prN N d S ≤ D.mass S

theorem do_prN_eq {α : Type} (N : ℕ) (d : Draw α) (S : α → Prop) :
    prN N d S = do_lc N (fun l => ∃ a r, d.run l = some (a, r) ∧ S a) := rfl

theorem do_prN_nonneg {α : Type} (N : ℕ) (d : Draw α) (S : α → Prop) : 0 ≤ prN N d S :=
  chance_nonneg _

theorem do_prN_le_one {α : Type} (N : ℕ) (d : Draw α) (S : α → Prop) : prN N d S ≤ 1 :=
  chance_le_one _

theorem do_dom_mono {α : Type} {d : Draw α} {D D' : FDist α} (h : Dom d D)
    (hm : ∀ S, D.mass S ≤ D'.mass S) : Dom d D' :=
  fun N S => (h N S).trans (hm S)

/-- A run with a known result decides the success event. -/
theorem do_exists_run_iff {α : Type} {d : Draw α} {l : Bits} {a₀ : α} {r₀ : Bits}
    (h : d.run l = some (a₀, r₀)) (S : α → Prop) :
    (∃ a r, d.run l = some (a, r) ∧ S a) ↔ S a₀ := by
  rw [h]
  constructor
  · rintro ⟨a, r, h', ha⟩
    have h'' := Option.some.inj h'
    rw [Prod.mk.injEq] at h''
    rw [h''.1]
    exact ha
  · intro ha
    exact ⟨a₀, r₀, rfl, ha⟩

theorem dom_pure {α : Type} (a : α) : Dom (pure a : Draw α) (FDist.dirac a) := by
  intro N S
  rw [do_prN_eq, FDist.mass_dirac, do_lc_congr (fun l => do_exists_run_iff (do_run_pure a l) S),
    do_lc_const]

theorem dom_toss : Dom toss FDist.coin := by
  intro N S
  rw [FDist.mass_coin]
  cases N with
  | zero =>
    rw [do_prN_eq, do_lc_zero, if_neg]
    · have h1 : (0:ℝ) ≤ if S true then 1 / 2 else 0 := by split_ifs <;> norm_num
      have h2 : (0:ℝ) ≤ if S false then 1 / 2 else 0 := by split_ifs <;> norm_num
      linarith
    · rintro ⟨a, r, h, _⟩
      exact absurd h (by simp [StateT.run, toss])
  | succ n =>
    rw [do_prN_eq, do_lc_succ]
    rw [do_lc_congr (fun l => do_exists_run_iff (rfl : toss.run (true :: l) = some (true, l)) S),
      do_lc_congr (fun l => do_exists_run_iff (rfl : toss.run (false :: l) = some (false, l)) S),
      do_lc_const, do_lc_const]
    apply le_of_eq
    split_ifs <;> norm_num

theorem do_clampR_of_le {q : ℝ} (h : q ≤ 0) : clampR q = 0 := by
  unfold clampR
  rw [min_eq_right (by linarith), max_eq_left h]

theorem do_clampR_of_ge {q : ℝ} (h : 1 ≤ q) : clampR q = 1 := by
  unfold clampR
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem do_clampR_of_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : clampR q = q := by
  unfold clampR
  rw [min_eq_right h1, max_eq_right h0]

theorem do_clampR_avg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    clampR (2 * q - 1) + clampR (2 * q) = 2 * clampR q := by
  rw [do_clampR_of_mem h0.le h1.le]
  rcases le_total q (1 / 2) with hq | hq
  · rw [do_clampR_of_le (q := 2 * q - 1) (by linarith),
      do_clampR_of_mem (q := 2 * q) (by linarith) (by linarith)]
    ring
  · rw [do_clampR_of_ge (q := 2 * q) (by linarith),
      do_clampR_of_mem (q := 2 * q - 1) (by linarith) (by linarith)]
    ring

theorem do_prN_flag_le {p : ℚ} (hp : p ≤ 0) (N : ℕ) (S : Bool → Prop) :
    prN N (flag p) S = (FDist.bern (p : ℝ)).mass S := by
  rw [do_prN_eq, FDist.mass_bern, do_clampR_of_le (by exact_mod_cast hp),
    do_lc_congr (fun l => do_exists_run_iff (d := flag p) (do_flagAux_le hp l) S), do_lc_const]
  split_ifs <;> norm_num

theorem do_prN_flag_ge {p : ℚ} (hp : 1 ≤ p) (N : ℕ) (S : Bool → Prop) :
    prN N (flag p) S = (FDist.bern (p : ℝ)).mass S := by
  rw [do_prN_eq, FDist.mass_bern, do_clampR_of_ge (by exact_mod_cast hp),
    do_lc_congr (fun l => do_exists_run_iff (d := flag p) (do_flagAux_ge hp l) S), do_lc_const]
  split_ifs <;> norm_num

theorem do_flag_run_cons {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) (l : Bits) :
    (flag p).run (b :: l) = (flag (2 * p - (b.toNat : ℚ))).run l :=
  do_flagAux_cons hp0 hp1 b l

theorem dom_flag (p : ℚ) : Dom (flag p) (FDist.bern (p : ℝ)) := by
  intro N
  induction N generalizing p with
  | zero =>
    intro S
    by_cases hp0 : p ≤ 0
    · exact le_of_eq (do_prN_flag_le hp0 0 S)
    by_cases hp1 : 1 ≤ p
    · exact le_of_eq (do_prN_flag_ge hp1 0 S)
    rw [do_prN_eq, do_lc_zero, if_neg]
    · exact FDist.mass_nonneg _ _
    · rintro ⟨a, r, h, _⟩
      change flagAux [] p = _ at h
      rw [flagAux.eq_1, if_neg hp0, if_neg hp1] at h
      exact absurd h (by simp)
  | succ n ih =>
    intro S
    by_cases hp0 : p ≤ 0
    · exact le_of_eq (do_prN_flag_le hp0 _ S)
    by_cases hp1 : 1 ≤ p
    · exact le_of_eq (do_prN_flag_ge hp1 _ S)
    have hlt0 : 0 < p := lt_of_not_ge hp0
    have hlt1 : p < 1 := lt_of_not_ge hp1
    rw [do_prN_eq, do_lc_succ]
    simp only [do_flag_run_cons hlt0 hlt1]
    have h1 : do_lc n (fun l => ∃ a r, (flag (2 * p - (true.toNat : ℚ))).run l = some (a, r) ∧ S a)
        ≤ (FDist.bern ((2 * p - (true.toNat : ℚ) : ℚ) : ℝ)).mass S := ih _ S
    have h2 : do_lc n (fun l => ∃ a r, (flag (2 * p - (false.toNat : ℚ))).run l = some (a, r) ∧ S a)
        ≤ (FDist.bern ((2 * p - (false.toNat : ℚ) : ℚ) : ℝ)).mass S := ih _ S
    have e1 : (((2 * p - (true.toNat : ℚ)) : ℚ) : ℝ) = 2 * (p : ℝ) - 1 := by push_cast; simp
    have e2 : (((2 * p - (false.toNat : ℚ)) : ℚ) : ℝ) = 2 * (p : ℝ) := by push_cast; simp
    rw [e1, FDist.mass_bern] at h1
    rw [e2, FDist.mass_bern] at h2
    rw [FDist.mass_bern]
    have hc := do_clampR_avg (q := (p : ℝ)) (by exact_mod_cast hlt0) (by exact_mod_cast hlt1)
    by_cases hT : S true <;> by_cases hF : S false <;> simp only [hT, hF, if_true, if_false] at h1 h2 ⊢ <;> linarith

/-- The finite set of outcomes of `d` on tapes of length `N`. -/
def do_outs {α : Type} (N : ℕ) (d : Draw α) : Finset α :=
  Finset.univ.biUnion fun u : Tape N =>
    match d.run (List.ofFn u) with
    | some (a, _) => {a}
    | none => ∅

theorem do_mem_outs {α : Type} {N : ℕ} {d : Draw α} {u : Tape N} {a : α} {r : Bits}
    (h : d.run (List.ofFn u) = some (a, r)) : a ∈ do_outs N d := by
  unfold do_outs
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩
  rw [h]
  exact Finset.mem_singleton_self a

/-- `s` is an accepting prefix for the outcome `a` of `d`. -/
def do_acc {α : Type} (d : Draw α) (a : α) (s : Bits) : Prop := ∀ t, d.run (s ++ t) = some (a, t)

theorem do_acc_run {α : Type} {d : Draw α} {a : α} {l : Bits} {k : ℕ}
    (h : do_acc d a (l.take k)) : d.run l = some (a, l.drop k) := by
  have := h (l.drop k)
  rwa [List.take_append_drop] at this

/-- The probabilities of consuming exactly `k` bits with outcome `a` add up to at most the
probability of outcome `a`. -/
theorem do_sum_acc_le {α : Type} (d : Draw α) (N : ℕ) (a : α) :
    ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k))
      ≤ prN N d (fun b => b = a) := by
  unfold do_lc
  rw [do_prN_eq]
  unfold do_lc
  refine do_sum_chance_le _ _ _ ?_ ?_
  · intro i hi j hj u hu hv
    have h1 := do_acc_run hu
    have h2 := do_acc_run hv
    rw [h1] at h2
    have h3 := congrArg (fun o => Option.map (fun p => p.2.length) o) h2
    simp only [Option.map_some, List.length_drop, List.length_ofFn, Option.some.injEq] at h3
    rw [Finset.mem_range] at hi hj
    omega
  · intro i _ u hu
    exact ⟨a, _, do_acc_run hu, rfl⟩

/-- Domination of a bind; only the first draw needs to be sequential. -/
theorem do_dom_bind {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d)
    {D : FDist α} {E : α → FDist β} (hD : Dom d D) (hE : ∀ a ∈ D.supp, Dom (f a) (E a)) :
    Dom (d >>= f) (D.bind E) := by
  intro N S
  have step1 : prN N (d >>= f) S ≤ chance (fun u : Tape N =>
      ∃ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
        do_acc d p.2 ((List.ofFn u).take p.1) ∧
          ∃ b r, (f p.2).run ((List.ofFn u).drop p.1) = some (b, r) ∧ S b) := by
    refine chance_mono ?_
    rintro u ⟨b, r, h, hb⟩
    obtain ⟨a, w1, h1, h2⟩ := bind_run_some d f h
    obtain ⟨s, hs, hacc⟩ := hd _ a w1 h1
    have hlen : s.length ≤ N := by
      have := congrArg List.length hs
      rw [List.length_append, List.length_ofFn] at this
      omega
    refine ⟨(s.length, a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), do_mem_outs h1⟩, ?_, ?_⟩
    · show do_acc d a ((List.ofFn u).take s.length)
      rw [hs, List.take_left' rfl]
      exact hacc
    · show ∃ b r, (f a).run ((List.ofFn u).drop s.length) = some (b, r) ∧ S b
      rw [hs, List.drop_left' rfl]
      exact ⟨b, r, h2, hb⟩
  have step2 := chance_biUnion_le (Finset.range (N + 1) ×ˢ do_outs N d)
    (fun (p : ℕ × α) (u : Tape N) => do_acc d p.2 ((List.ofFn u).take p.1) ∧
          ∃ b r, (f p.2).run ((List.ofFn u).drop p.1) = some (b, r) ∧ S b)
  have step3 : ∀ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      chance (fun u : Tape N => do_acc d p.2 ((List.ofFn u).take p.1) ∧
          ∃ b r, (f p.2).run ((List.ofFn u).drop p.1) = some (b, r) ∧ S b)
        = do_lc N (fun l => do_acc d p.2 (l.take p.1)) * prN (N - p.1) (f p.2) S := by
    intro p hp
    have hk : p.1 ≤ N := by
      rw [Finset.mem_product, Finset.mem_range] at hp
      omega
    exact do_lc_split hk (do_acc d p.2) (fun l => ∃ b r, (f p.2).run l = some (b, r) ∧ S b)
  have per_a : ∀ a, ∑ k ∈ Finset.range (N + 1),
      do_lc N (fun l => do_acc d a (l.take k)) * prN (N - k) (f a) S
        ≤ if a ∈ D.supp then D.w a * (E a).mass S else 0 := by
    intro a
    have hsum : ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)) ≤ D.w a :=
      (do_sum_acc_le d N a).trans ((hD N _).trans (le_of_eq (D.mass_eq_w a)))
    by_cases ha : a ∈ D.supp
    · rw [if_pos ha]
      calc ∑ k ∈ Finset.range (N + 1),
            do_lc N (fun l => do_acc d a (l.take k)) * prN (N - k) (f a) S
          ≤ ∑ k ∈ Finset.range (N + 1),
            do_lc N (fun l => do_acc d a (l.take k)) * (E a).mass S :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hE a ha (N - k) S) (do_lc_nonneg _ _)
        _ = (∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)))
              * (E a).mass S := (Finset.sum_mul _ _ _).symm
        _ ≤ D.w a * (E a).mass S := mul_le_mul_of_nonneg_right hsum (FDist.mass_nonneg _ _)
    · rw [if_neg ha]
      calc ∑ k ∈ Finset.range (N + 1),
            do_lc N (fun l => do_acc d a (l.take k)) * prN (N - k) (f a) S
          ≤ ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_of_le_one_right (do_lc_nonneg _ _) (do_prN_le_one _ _ _)
        _ ≤ D.w a := hsum
        _ = 0 := D.zero_of_notMem a ha
  calc prN N (d >>= f) S
      ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          chance (fun u : Tape N => do_acc d p.2 ((List.ofFn u).take p.1) ∧
            ∃ b r, (f p.2).run ((List.ofFn u).drop p.1) = some (b, r) ∧ S b) :=
        step1.trans step2
    _ = ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          do_lc N (fun l => do_acc d p.2 (l.take p.1)) * prN (N - p.1) (f p.2) S :=
        Finset.sum_congr rfl step3
    _ = ∑ a ∈ do_outs N d, ∑ k ∈ Finset.range (N + 1),
          do_lc N (fun l => do_acc d a (l.take k)) * prN (N - k) (f a) S := by
        rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ a ∈ do_outs N d, if a ∈ D.supp then D.w a * (E a).mass S else 0 :=
        Finset.sum_le_sum fun a _ => per_a a
    _ = ∑ a ∈ (do_outs N d).filter (fun a => a ∈ D.supp), D.w a * (E a).mass S :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ a ∈ D.supp, D.w a * (E a).mass S := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro a ha
          exact (Finset.mem_filter.mp ha).2
        · intro a _ _
          exact mul_nonneg (D.nonneg a) (FDist.mass_nonneg _ _)
    _ = (D.bind E).mass S := (FDist.mass_bind D E S).symm

set_option linter.unusedVariables false in
theorem dom_bind {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d) (hf : ∀ a, Seq (f a))
    {D : FDist α} {E : α → FDist β} (hD : Dom d D) (hE : ∀ a ∈ D.supp, Dom (f a) (E a)) :
    Dom (d >>= f) (D.bind E) :=
  do_dom_bind hd hD hE

theorem dom_map {α β : Type} {d : Draw α} (g : α → β) (hd : Seq d) {D : FDist α}
    (hD : Dom d D) :
    Dom (d >>= fun a => pure (g a)) (D.bind fun a => FDist.dirac (g a)) :=
  do_dom_bind hd hD fun a _ => dom_pure (g a)

theorem do_seq_ite {α : Type} (c : Prop) [Decidable c] {d₁ d₂ : Draw α} (h₁ : Seq d₁)
    (h₂ : Seq d₂) : Seq (if c then d₁ else d₂) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h₁
  · rw [if_neg hc]; exact h₂

theorem do_dom_ite {α : Type} (c : Prop) [Decidable c] {d₁ d₂ : Draw α} {D₁ D₂ : FDist α}
    (h₁ : Dom d₁ D₁) (h₂ : Dom d₂ D₂) : Dom (if c then d₁ else d₂) (if c then D₁ else D₂) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h₁
  · rw [if_neg hc, if_neg hc]; exact h₂

theorem do_mass_coin_bind_unif (k : ℕ) (S : ℕ → Prop) :
    (FDist.coin.bind fun b => (FDist.unif k).bind fun j => FDist.dirac (b.toNat * 2 ^ k + j)).mass S
      = (FDist.unif (k + 1)).mass S := by
  rw [FDist.mass_bind, FDist.mass_unif, pow_succ, mul_two, Finset.sum_range_add]
  change ∑ b : Bool, (1 / 2 : ℝ) * _ = _
  rw [Fintype.sum_bool, add_comm]
  simp only [FDist.mass_bind, FDist.mass_dirac, Finset.mul_sum, Bool.toNat_true, Bool.toNat_false,
    one_mul, zero_mul, zero_add]
  have hw : ∀ j ∈ (FDist.unif k).supp, (FDist.unif k).w j = 1 / 2 ^ k := by
    intro j hj
    change j ∈ Finset.range (2 ^ k) at hj
    rw [Finset.mem_range] at hj
    change (if j < 2 ^ k then (1:ℝ) / 2 ^ k else 0) = _
    rw [if_pos hj]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hw j hj]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hw j hj]
    split_ifs <;> ring

theorem dom_bits (k : ℕ) : Dom (bits k) (FDist.unif k) := by
  induction k with
  | zero =>
    refine do_dom_mono (show Dom (pure 0 : Draw ℕ) _ from dom_pure 0) fun S => le_of_eq ?_
    rw [FDist.mass_dirac, FDist.mass_unif]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, div_one]
  | succ k ih =>
    rw [do_bits_succ]
    refine do_dom_mono (do_dom_bind seq_toss dom_toss fun b _ =>
      do_dom_bind (seq_bits k) ih fun j _ => dom_pure _) fun S => le_of_eq ?_
    exact do_mass_coin_bind_unif k S

namespace FDist

/-- The ideal counterpart of `List.filterM`. -/
def filterM {α : Type} : List α → (α → FDist Bool) → FDist (List α)
  | [], _ => dirac []
  | x :: xs, P => (P x).bind fun b => (filterM xs P).bind fun ys => dirac (bif b then x :: ys else ys)

/-- The ideal counterpart of `List.mapM`. -/
def mapM {α β : Type} : List α → (α → FDist β) → FDist (List β)
  | [], _ => dirac []
  | x :: xs, F => (F x).bind fun b => (mapM xs F).bind fun bs => dirac (b :: bs)

/-- The ideal counterpart of `List.foldlM`. -/
def foldlM {α β : Type} : List α → (β → α → FDist β) → β → FDist β
  | [], _, b₀ => dirac b₀
  | x :: xs, G, b₀ => (G b₀ x).bind fun b => foldlM xs G b

/-- The ideal counterpart of `select`. -/
def select {α : Type} (xs : List α) (P : α → FDist Bool) : FDist (Finset α) :=
  (filterM xs P).bind fun ys => dirac ys.toFinset

end FDist

theorem dom_filterM {α : Type} (xs : List α) (p : α → Draw Bool) (P : α → FDist Bool)
    (hs : ∀ x, Seq (p x)) (hd : ∀ x ∈ xs, Dom (p x) (P x)) :
    Dom (xs.filterM p) (FDist.filterM xs P) := by
  induction xs with
  | nil =>
    rw [do_filterM_nil]
    exact dom_pure _
  | cons x xs ih =>
    rw [do_filterM_cons]
    exact do_dom_bind (hs x) (hd x List.mem_cons_self) fun b _ =>
      do_dom_bind (seq_filterM xs p hs) (ih fun y hy => hd y (List.mem_cons_of_mem x hy))
        fun ys _ => dom_pure _

theorem dom_mapM {α β : Type} (xs : List α) (f : α → Draw β) (F : α → FDist β)
    (hs : ∀ x, Seq (f x)) (hd : ∀ x ∈ xs, Dom (f x) (F x)) :
    Dom (xs.mapM f) (FDist.mapM xs F) := by
  induction xs with
  | nil =>
    rw [List.mapM_nil]
    exact dom_pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact do_dom_bind (hs x) (hd x List.mem_cons_self) fun b _ =>
      do_dom_bind (seq_mapM xs f hs) (ih fun y hy => hd y (List.mem_cons_of_mem x hy))
        fun bs _ => dom_pure _

theorem dom_foldlM {α β : Type} (xs : List α) (f : β → α → Draw β) (G : β → α → FDist β)
    (hs : ∀ b x, Seq (f b x)) (hd : ∀ b, ∀ x ∈ xs, Dom (f b x) (G b x)) (b₀ : β) :
    Dom (xs.foldlM f b₀) (FDist.foldlM xs G b₀) := by
  induction xs generalizing b₀ with
  | nil =>
    rw [List.foldlM_nil]
    exact dom_pure _
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact do_dom_bind (hs b₀ x) (hd b₀ x List.mem_cons_self) fun b _ =>
      ih (fun b' y hy => hd b' y (List.mem_cons_of_mem x hy)) b

theorem do_dom_select {α : Type} (xs : List α) (p : α → Draw Bool) (P : α → FDist Bool)
    (hs : ∀ x, Seq (p x)) (hd : ∀ x ∈ xs, Dom (p x) (P x)) :
    Dom (select xs p) (FDist.select xs P) := by
  rw [do_select_eq]
  exact do_dom_bind (seq_filterM xs p hs) (dom_filterM xs p P hs hd) fun ys _ => dom_pure _

end Forest.Est
