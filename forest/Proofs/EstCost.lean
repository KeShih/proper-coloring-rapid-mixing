import Proofs.EstDom

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-!
# Est: expected number of bits read

`costN N d` is the average, over a uniform tape of length `N`, of the number of bits a run of `d`
reads, where a failed run (out of bits) is charged all `N` bits.  Markov's inequality then bounds
the probability of running out of bits (`fail_le_cost`), and costs add along binds
(`cost_bind`, `cost_bind_le`) and the list combinators.  The primitives cost at most `1` (`toss`),
`k` (`bits k`) and `2` (`flag p`, Lemma `count:bits`).

The key step `co_cost_bind_eq` writes the bits read by `d >>= f` as those read by `d` plus those
read by `f a` on the rest of the tape, splits the tapes by the length `k` of the prefix consumed
by `d` and its outcome `a`, and factors the tape as prefix × suffix (`co_E_split`), as in
`do_dom_bind`.
-/

/-- Bits read on a uniform tape of length `N`, counting all `N` bits when the run fails;
averaged over the tape. -/
def costN {α : Type} (N : ℕ) (d : Draw α) : ℝ :=
  (∑ u : Tape N, match d.run (List.ofFn u) with
    | some (_, r) => ((N : ℝ) - r.length)
    | none => (N : ℝ)) / 2 ^ N

/-! ### Averages over the tape. -/

/-- The average of a function of the tape. -/
def co_E (N : ℕ) (g : Bits → ℝ) : ℝ := (∑ u : Tape N, g (List.ofFn u)) / 2 ^ N

theorem co_E_congr {N : ℕ} {g h : Bits → ℝ}
    (H : ∀ u : Tape N, g (List.ofFn u) = h (List.ofFn u)) : co_E N g = co_E N h := by
  unfold co_E
  rw [Finset.sum_congr rfl fun u _ => H u]

theorem co_E_mono {N : ℕ} {g h : Bits → ℝ}
    (H : ∀ u : Tape N, g (List.ofFn u) ≤ h (List.ofFn u)) : co_E N g ≤ co_E N h := by
  unfold co_E
  gcongr with u _
  exact H u

theorem co_E_const (N : ℕ) (c : ℝ) : co_E N (fun _ => c) = c := by
  unfold co_E
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem co_E_add (N : ℕ) (g h : Bits → ℝ) :
    co_E N (fun l => g l + h l) = co_E N g + co_E N h := by
  unfold co_E
  rw [Finset.sum_add_distrib, add_div]

theorem co_E_sum {ι : Type} (N : ℕ) (I : Finset ι) (g : ι → Bits → ℝ) :
    co_E N (fun l => ∑ i ∈ I, g i l) = ∑ i ∈ I, co_E N (g i) := by
  unfold co_E
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Splitting off the first bit of the tape. -/
theorem co_E_succ (n : ℕ) (g : Bits → ℝ) :
    co_E (n + 1) g = (co_E n (fun l => g (true :: l)) + co_E n (fun l => g (false :: l))) / 2 := by
  unfold co_E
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

/-- Independence of a prefix event and a function of the rest of the tape. -/
theorem co_E_append (k m : ℕ) (P : Bits → Prop) (g : Bits → ℝ) :
    co_E (k + m) (fun l => if P (l.take k) then g (l.drop k) else 0) = do_lc k P * co_E m g := by
  unfold co_E do_lc
  rw [do_chance_sum, ← (Fin.appendEquiv k m).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (s : Tape k) (t : Tape m),
      List.ofFn ((Fin.appendEquiv k m) (s, t)) = List.ofFn s ++ List.ofFn t := by
    intro s t
    have : (Fin.appendEquiv k m) (s, t) = Fin.append s t := by
      funext i
      rw [Fin.appendEquiv_apply]
    rw [this, List.ofFn_fin_append]
  simp only [h, List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]
  have h2 : ∀ (s : Tape k) (t : Tape m),
      (if P (List.ofFn s) then g (List.ofFn t) else 0)
        = (if P (List.ofFn s) then (1:ℝ) else 0) * g (List.ofFn t) := by
    intro s t
    by_cases hP : P (List.ofFn s)
    · rw [if_pos hP, if_pos hP, one_mul]
    · rw [if_neg hP, if_neg hP, zero_mul]
  simp only [h2]
  rw [← Finset.sum_mul_sum, pow_add]
  field_simp

/-- The prefix/suffix product formula on a tape of length `N ≥ k`. -/
theorem co_E_split {N k : ℕ} (hk : k ≤ N) (P : Bits → Prop) (g : Bits → ℝ) :
    co_E N (fun l => if P (l.take k) then g (l.drop k) else 0)
      = do_lc N (fun l => P (l.take k)) * co_E (N - k) g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, co_E_append]
  have h2 := do_lc_append k m P (fun _ => True)
  simp only [and_true] at h2
  rw [h2, do_lc_const, if_pos trivial, mul_one]

/-! ### Bits read by one run. -/

/-- Bits read by a run on `l`, all of `l` when the run fails. -/
def co_used {α : Type} (d : Draw α) (l : Bits) : ℝ :=
  match d.run l with
  | some (_, r) => (l.length : ℝ) - r.length
  | none => l.length

theorem co_used_none {α : Type} {d : Draw α} {l : Bits} (h : d.run l = none) :
    co_used d l = l.length := by
  unfold co_used
  rw [h]

theorem co_used_some {α : Type} {d : Draw α} {l : Bits} {a : α} {r : Bits}
    (h : d.run l = some (a, r)) : co_used d l = (l.length : ℝ) - r.length := by
  unfold co_used
  rw [h]

theorem co_costN_eq {α : Type} (N : ℕ) (d : Draw α) : costN N d = co_E N (co_used d) := by
  unfold costN co_E
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases h : d.run (List.ofFn u) with _ | ⟨a, r⟩
  · rw [co_used_none h, List.length_ofFn]
  · rw [co_used_some h, List.length_ofFn]

/-- A sequential draw never reads more bits than it is given. -/
theorem co_used_nonneg {α : Type} {d : Draw α} (hd : Seq d) (l : Bits) : 0 ≤ co_used d l := by
  rcases h : d.run l with _ | ⟨a, r⟩
  · rw [co_used_none h]
    exact Nat.cast_nonneg _
  · rw [co_used_some h]
    obtain ⟨s, hs, _⟩ := hd l a r h
    rw [hs, List.length_append]
    push_cast
    linarith [(Nat.cast_nonneg s.length : (0:ℝ) ≤ s.length)]

/-- The bits read after a run of `d` by the continuation `f`. -/
def co_next {α β : Type} (d : Draw α) (f : α → Draw β) (l : Bits) : ℝ :=
  match d.run l with
  | some (a, r) => co_used (f a) r
  | none => 0

theorem co_next_none {α β : Type} {d : Draw α} (f : α → Draw β) {l : Bits}
    (h : d.run l = none) : co_next d f l = 0 := by
  unfold co_next
  rw [h]

theorem co_next_some {α β : Type} {d : Draw α} (f : α → Draw β) {l : Bits} {a : α} {r : Bits}
    (h : d.run l = some (a, r)) : co_next d f l = co_used (f a) r := by
  unfold co_next
  rw [h]

theorem co_used_bind {α β : Type} (d : Draw α) (f : α → Draw β) (l : Bits) :
    co_used (d >>= f) l = co_used d l + co_next d f l := by
  rcases h : d.run l with _ | ⟨a, r⟩
  · have h1 : (d >>= f).run l = none := by
      change (d.run l).bind (fun p => (f p.1).run p.2) = none
      rw [h, Option.bind_none]
    rw [co_used_none h1, co_used_none h, co_next_none f h, add_zero]
  · rw [co_used_some h, co_next_some f h]
    have h1 := do_run_bind_of_some f h
    rcases h2 : (f a).run r with _ | ⟨b, r'⟩
    · rw [co_used_none (h1.trans h2), co_used_none h2]
      ring
    · rw [co_used_some (h1.trans h2), co_used_some h2]
      ring

/-- On a tape of length `N`, the bits read by the continuation, split by the length of the prefix
consumed by `d` and its outcome. -/
theorem co_next_eq_sum {α β : Type} {d : Draw α} (hd : Seq d) (f : α → Draw β) {N : ℕ}
    (u : Tape N) :
    co_next d f (List.ofFn u) = ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      if do_acc d p.2 ((List.ofFn u).take p.1) then co_used (f p.2) ((List.ofFn u).drop p.1)
      else 0 := by
  have hN : (List.ofFn u).length = N := List.length_ofFn
  rcases h : d.run (List.ofFn u) with _ | ⟨a, r⟩
  · rw [co_next_none f h]
    symm
    refine Finset.sum_eq_zero fun p _ => if_neg fun hacc => ?_
    rw [do_acc_run hacc] at h
    simp at h
  · rw [co_next_some f h]
    obtain ⟨s, hs, hacc⟩ := hd _ a r h
    have hlen : s.length + r.length = N := by rw [← hN, hs, List.length_append]
    rw [Finset.sum_eq_single (s.length, a)]
    · have ht : (List.ofFn u).take s.length = s := by rw [hs, List.take_left' rfl]
      have hdr : (List.ofFn u).drop s.length = r := by rw [hs, List.drop_left' rfl]
      show co_used (f a) r = if do_acc d a ((List.ofFn u).take s.length)
        then co_used (f a) ((List.ofFn u).drop s.length) else 0
      rw [ht, hdr, if_pos (show do_acc d a s from hacc)]
    · intro p hp hne
      refine if_neg fun hacc' => hne ?_
      have h2 := do_acc_run hacc'
      rw [h] at h2
      have h3 := Option.some.inj h2
      rw [Prod.mk.injEq] at h3
      obtain ⟨h4, h5⟩ := h3
      have h6 := congrArg List.length h5
      rw [List.length_drop, hN] at h6
      have hp1 : p.1 ≤ N := by
        rw [Finset.mem_product, Finset.mem_range] at hp
        omega
      refine Prod.ext ?_ h4.symm
      show p.1 = s.length
      omega
    · intro hnot
      exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), do_mem_outs h⟩) hnot

/-- The cost of a bind: the cost of `d` plus the cost of `f a` on the rest of the tape, weighted
by the probability that `d` consumes exactly `k` bits with outcome `a`. -/
theorem co_cost_bind_eq {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d) (N : ℕ) :
    costN N (d >>= f) = costN N d + ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      do_lc N (fun l => do_acc d p.2 (l.take p.1)) * costN (N - p.1) (f p.2) := by
  have e1 : co_used (d >>= f) = fun l => co_used d l + co_next d f l :=
    funext fun l => co_used_bind d f l
  have e2 : co_E N (co_next d f) = co_E N (fun l => ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      if do_acc d p.2 (l.take p.1) then co_used (f p.2) (l.drop p.1) else 0) :=
    co_E_congr fun u => co_next_eq_sum hd f u
  rw [co_costN_eq, co_costN_eq, e1, co_E_add, e2, co_E_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hk : p.1 ≤ N := by
    rw [Finset.mem_product, Finset.mem_range] at hp
    omega
  rw [co_E_split hk, co_costN_eq]

/-- The events "`d` consumes exactly the first `k` bits, with outcome `a`" are disjoint. -/
theorem co_sum_acc_le_one {α : Type} (d : Draw α) (N : ℕ) :
    ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d, do_lc N (fun l => do_acc d p.2 (l.take p.1)) ≤ 1 := by
  unfold do_lc
  refine (do_sum_chance_le _ _ (fun _ => True) ?_ ?_).trans (chance_le_one _)
  · intro p hp q hq u hu hv
    have h1 := do_acc_run hu
    have h2 := do_acc_run hv
    rw [h1] at h2
    have h3 := Option.some.inj h2
    rw [Prod.mk.injEq] at h3
    have h4 := congrArg List.length h3.2
    simp only [List.length_drop, List.length_ofFn] at h4
    rw [Finset.mem_product, Finset.mem_range] at hp hq
    exact Prod.ext (by omega) h3.1
  · intro _ _ _ _
    trivial

/-! ### Main statements. -/

/-- A sequential draw has nonnegative cost. -/
theorem costN_nonneg {α : Type} (N : ℕ) (d : Draw α) (hd : Seq d) : 0 ≤ costN N d := by
  rw [co_costN_eq]
  refine le_trans (le_of_eq (co_E_const N 0).symm) (co_E_mono fun u => ?_)
  exact co_used_nonneg hd _

/-- Markov: failure costs all `N` bits. -/
theorem fail_le_cost {α : Type} (N : ℕ) (d : Draw α) (hd : Seq d) :
    (N : ℝ) * chance (fun u : Tape N => d.run (List.ofFn u) = none) ≤ costN N d := by
  rw [do_chance_sum, co_costN_eq]
  unfold co_E
  rw [← mul_div_assoc, Finset.mul_sum]
  gcongr with u _
  rcases h : d.run (List.ofFn u) with _ | ⟨a, r⟩
  · rw [if_pos rfl, co_used_none h, List.length_ofFn, mul_one]
  · rw [if_neg (show ¬ (some (a, r) = none) by simp), mul_zero]
    exact co_used_nonneg hd _

theorem co_used_pure {α : Type} (a : α) (l : Bits) : co_used (pure a : Draw α) l = 0 := by
  rw [co_used_some (do_run_pure a l), sub_self]

theorem cost_pure {α : Type} (N : ℕ) (a : α) : costN N (pure a : Draw α) = 0 := by
  rw [co_costN_eq, co_E_congr (h := fun _ => 0) (fun u => co_used_pure a _), co_E_const]

/-- Mapping the outcome costs nothing. -/
theorem cost_map {α β : Type} (d : Draw α) (g : α → β) (N : ℕ) :
    costN N (d >>= fun a => pure (g a)) = costN N d := by
  rw [co_costN_eq, co_costN_eq]
  refine co_E_congr fun u => ?_
  rw [co_used_bind]
  rcases h : d.run (List.ofFn u) with _ | ⟨a, r⟩
  · rw [co_next_none _ h, add_zero]
  · rw [co_next_some _ h, co_used_pure, add_zero]

theorem cost_ite {α : Type} (c : Prop) [Decidable c] (d₁ d₂ : Draw α) (N : ℕ) :
    costN N (if c then d₁ else d₂) = if c then costN N d₁ else costN N d₂ := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]

theorem co_used_toss_le (l : Bits) : co_used toss l ≤ 1 := by
  cases l with
  | nil =>
    rw [co_used_none (rfl : toss.run [] = none)]
    simp
  | cons b bs =>
    rw [co_used_some (rfl : toss.run (b :: bs) = some (b, bs)), List.length_cons]
    push_cast
    linarith

theorem cost_toss (N : ℕ) : costN N toss ≤ 1 := by
  rw [co_costN_eq]
  exact (co_E_mono (h := fun _ => 1) fun u => co_used_toss_le _).trans (le_of_eq (co_E_const N 1))

/-- Costs add along a bind; the second cost is averaged under any dominating law of the first
outcome. -/
theorem cost_bind {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d) {D : FDist α}
    (hD : Dom d D) (c : α → ℝ) (hc : ∀ a, 0 ≤ c a) (hf : ∀ a ∈ D.supp, ∀ N, costN N (f a) ≤ c a)
    (N : ℕ) : costN N (d >>= f) ≤ costN N d + ∑ a ∈ D.supp, D.w a * c a := by
  have per_a : ∀ a, ∑ k ∈ Finset.range (N + 1),
      do_lc N (fun l => do_acc d a (l.take k)) * costN (N - k) (f a)
        ≤ if a ∈ D.supp then D.w a * c a else 0 := by
    intro a
    have hsum : ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)) ≤ D.w a :=
      (do_sum_acc_le d N a).trans ((hD N _).trans (le_of_eq (D.mass_eq_w a)))
    by_cases ha : a ∈ D.supp
    · rw [if_pos ha]
      calc ∑ k ∈ Finset.range (N + 1),
            do_lc N (fun l => do_acc d a (l.take k)) * costN (N - k) (f a)
          ≤ ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)) * c a :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hf a ha (N - k)) (do_lc_nonneg _ _)
        _ = (∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k))) * c a :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ D.w a * c a := mul_le_mul_of_nonneg_right hsum (hc a)
    · rw [if_neg ha]
      have h0 : ∑ k ∈ Finset.range (N + 1), do_lc N (fun l => do_acc d a (l.take k)) = 0 :=
        le_antisymm (hsum.trans (le_of_eq (D.zero_of_notMem a ha)))
          (Finset.sum_nonneg fun k _ => do_lc_nonneg _ _)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => do_lc_nonneg _ _).mp h0
      exact le_of_eq (Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul])
  have key : ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      do_lc N (fun l => do_acc d p.2 (l.take p.1)) * costN (N - p.1) (f p.2)
        ≤ ∑ a ∈ D.supp, D.w a * c a := by
    calc ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          do_lc N (fun l => do_acc d p.2 (l.take p.1)) * costN (N - p.1) (f p.2)
        = ∑ a ∈ do_outs N d, ∑ k ∈ Finset.range (N + 1),
          do_lc N (fun l => do_acc d a (l.take k)) * costN (N - k) (f a) := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑ a ∈ do_outs N d, if a ∈ D.supp then D.w a * c a else 0 :=
          Finset.sum_le_sum fun a _ => per_a a
      _ = ∑ a ∈ (do_outs N d).filter (fun a => a ∈ D.supp), D.w a * c a :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ a ∈ D.supp, D.w a * c a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro a ha
            exact (Finset.mem_filter.mp ha).2
          · intro a _ _
            exact mul_nonneg (D.nonneg a) (hc a)
  rw [co_cost_bind_eq hd]
  linarith

/-- Uniform version, no dominating law needed. -/
theorem cost_bind_le {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Seq d) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ a N, costN N (f a) ≤ c) (N : ℕ) :
    costN N (d >>= f) ≤ costN N d + c := by
  have key : ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
      do_lc N (fun l => do_acc d p.2 (l.take p.1)) * costN (N - p.1) (f p.2) ≤ c := by
    calc ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          do_lc N (fun l => do_acc d p.2 (l.take p.1)) * costN (N - p.1) (f p.2)
        ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          do_lc N (fun l => do_acc d p.2 (l.take p.1)) * c :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hf _ _) (do_lc_nonneg _ _)
      _ = (∑ p ∈ Finset.range (N + 1) ×ˢ do_outs N d,
          do_lc N (fun l => do_acc d p.2 (l.take p.1))) * c := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (co_sum_acc_le_one d N) hc
      _ = c := one_mul c
  rw [co_cost_bind_eq hd]
  linarith

theorem cost_bits (N k : ℕ) : costN N (bits k) ≤ k := by
  induction k generalizing N with
  | zero =>
    rw [show bits 0 = (pure 0 : Draw ℕ) from rfl, cost_pure]
    simp
  | succ k ih =>
    rw [do_bits_succ]
    have h : costN N (toss >>= fun b => bits k >>= fun j => pure (b.toNat * 2 ^ k + j))
        ≤ costN N toss + k :=
      cost_bind_le seq_toss _ (Nat.cast_nonneg k)
        (fun b N' => (le_of_eq (cost_map (bits k) (fun j => b.toNat * 2 ^ k + j) N')).trans
          (ih N')) N
    have ht := cost_toss N
    push_cast
    linarith

/-! ### Flags: two bits in expectation (Lemma `count:bits`). -/

theorem co_used_flag_out {p : ℚ} (hp : p ≤ 0 ∨ 1 ≤ p) (l : Bits) : co_used (flag p) l = 0 := by
  rcases hp with hp | hp
  · rw [co_used_some (show (flag p).run l = some (false, l) from do_flagAux_le hp l), sub_self]
  · rw [co_used_some (show (flag p).run l = some (true, l) from do_flagAux_ge hp l), sub_self]

theorem co_cost_flag_out {p : ℚ} (hp : p ≤ 0 ∨ 1 ≤ p) (N : ℕ) : costN N (flag p) = 0 := by
  rw [co_costN_eq, co_E_congr (h := fun _ => 0) (fun u => co_used_flag_out hp _), co_E_const]

/-- A step that reads one bit and continues with `e`. -/
theorem co_used_cons {α : Type} {d e : Draw α} {b : Bool} {l : Bits}
    (h : d.run (b :: l) = e.run l) : co_used d (b :: l) = 1 + co_used e l := by
  rcases h2 : e.run l with _ | ⟨a, r⟩
  · rw [co_used_none (h.trans h2), co_used_none h2, List.length_cons]
    push_cast
    ring
  · rw [co_used_some (h.trans h2), co_used_some h2, List.length_cons]
    push_cast
    ring

/-- On the empty tape nothing is read. -/
theorem co_cost_zero_le {α : Type} (d : Draw α) : costN 0 d ≤ 0 := by
  rw [co_costN_eq]
  refine (co_E_mono (h := fun _ => 0) fun u => ?_).trans (le_of_eq (co_E_const 0 0))
  rw [List.ofFn_zero]
  rcases h : d.run [] with _ | ⟨a, r⟩
  · rw [co_used_none h]
    simp
  · rw [co_used_some h]
    simp

theorem cost_flag (N : ℕ) (p : ℚ) : costN N (flag p) ≤ 2 := by
  induction N generalizing p with
  | zero => exact (co_cost_zero_le _).trans (by norm_num)
  | succ n ih =>
    by_cases hp0 : p ≤ 0
    · rw [co_cost_flag_out (Or.inl hp0)]
      norm_num
    by_cases hp1 : 1 ≤ p
    · rw [co_cost_flag_out (Or.inr hp1)]
      norm_num
    have hlt0 : 0 < p := lt_of_not_ge hp0
    have hlt1 : p < 1 := lt_of_not_ge hp1
    have hT : ∀ l, co_used (flag p) (true :: l) = 1 + co_used (flag (2 * p - 1)) l := by
      intro l
      refine co_used_cons ?_
      rw [do_flag_run_cons hlt0 hlt1, Bool.toNat_true, Nat.cast_one]
    have hF : ∀ l, co_used (flag p) (false :: l) = 1 + co_used (flag (2 * p)) l := by
      intro l
      refine co_used_cons ?_
      rw [do_flag_run_cons hlt0 hlt1, Bool.toNat_false, Nat.cast_zero, sub_zero]
    have eT : co_E n (fun l => co_used (flag p) (true :: l)) = 1 + costN n (flag (2 * p - 1)) := by
      rw [co_E_congr (h := fun l => 1 + co_used (flag (2 * p - 1)) l) (fun u => hT _), co_E_add,
        co_E_const, co_costN_eq]
    have eF : co_E n (fun l => co_used (flag p) (false :: l)) = 1 + costN n (flag (2 * p)) := by
      rw [co_E_congr (h := fun l => 1 + co_used (flag (2 * p)) l) (fun u => hF _), co_E_add,
        co_E_const, co_costN_eq]
    rw [co_costN_eq, co_E_succ, eT, eF]
    rcases le_total p (1 / 2) with hp | hp
    · rw [co_cost_flag_out (Or.inl (by linarith : 2 * p - 1 ≤ 0))]
      have := ih (2 * p)
      linarith
    · rw [co_cost_flag_out (Or.inr (by linarith : 1 ≤ 2 * p))]
      have := ih (2 * p - 1)
      linarith

/-! ### List combinators. -/

theorem cost_mapM {α β : Type} (xs : List α) (f : α → Draw β) (hs : ∀ x, Seq (f x)) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ x ∈ xs, ∀ N, costN N (f x) ≤ c) (N : ℕ) :
    costN N (xs.mapM f) ≤ xs.length * c := by
  induction xs generalizing N with
  | nil =>
    rw [List.mapM_nil, cost_pure]
    simp
  | cons x xs ih =>
    have ih' : ∀ N', costN N' (xs.mapM f) ≤ xs.length * c :=
      fun N' => ih (fun y hy N'' => hf y (List.mem_cons_of_mem x hy) N'') N'
    rw [List.mapM_cons]
    have h : costN N (f x >>= fun b => xs.mapM f >>= fun bs => pure (b :: bs))
        ≤ costN N (f x) + xs.length * c :=
      cost_bind_le (hs x) _ (mul_nonneg (Nat.cast_nonneg _) hc)
        (fun b N' => (le_of_eq (cost_map (xs.mapM f) (fun bs => b :: bs) N')).trans (ih' N')) N
    have h2 := hf x List.mem_cons_self N
    calc costN N (f x >>= fun b => xs.mapM f >>= fun bs => pure (b :: bs))
        ≤ c + xs.length * c := by linarith
      _ = ((x :: xs).length : ℝ) * c := by
        rw [List.length_cons]
        push_cast
        ring

theorem cost_foldlM {α β : Type} (xs : List α) (f : β → α → Draw β) (hs : ∀ b x, Seq (f b x))
    (c : ℝ) (hc : 0 ≤ c) (hf : ∀ b, ∀ x ∈ xs, ∀ N, costN N (f b x) ≤ c) (b₀ : β) (N : ℕ) :
    costN N (xs.foldlM f b₀) ≤ xs.length * c := by
  induction xs generalizing b₀ N with
  | nil =>
    rw [List.foldlM_nil, cost_pure]
    simp
  | cons x xs ih =>
    have ih' : ∀ b N', costN N' (xs.foldlM f b) ≤ xs.length * c :=
      fun b N' => ih (fun b' y hy N'' => hf b' y (List.mem_cons_of_mem x hy) N'') b N'
    rw [List.foldlM_cons]
    have h : costN N (f b₀ x >>= fun b => xs.foldlM f b) ≤ costN N (f b₀ x) + xs.length * c :=
      cost_bind_le (hs b₀ x) _ (mul_nonneg (Nat.cast_nonneg _) hc) (fun b N' => ih' b N') N
    have h2 := hf b₀ x List.mem_cons_self N
    calc costN N (f b₀ x >>= fun b => xs.foldlM f b)
        ≤ c + xs.length * c := by linarith
      _ = ((x :: xs).length : ℝ) * c := by
        rw [List.length_cons]
        push_cast
        ring

theorem co_sum_map_nonneg {α : Type} (xs : List α) (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ (xs.map c).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact hc a

theorem cost_filterM {α : Type} (xs : List α) (p : α → Draw Bool) (hs : ∀ x, Seq (p x))
    (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) (hf : ∀ x ∈ xs, ∀ N, costN N (p x) ≤ c x) (N : ℕ) :
    costN N (xs.filterM p) ≤ (xs.map c).sum := by
  induction xs generalizing N with
  | nil =>
    rw [do_filterM_nil, cost_pure]
    simp
  | cons x xs ih =>
    have ih' : ∀ N', costN N' (xs.filterM p) ≤ (xs.map c).sum :=
      fun N' => ih (fun y hy N'' => hf y (List.mem_cons_of_mem x hy) N'') N'
    rw [do_filterM_cons, List.map_cons, List.sum_cons]
    have h : costN N (p x >>= fun b => xs.filterM p >>= fun ys => pure (bif b then x :: ys else ys))
        ≤ costN N (p x) + (xs.map c).sum :=
      cost_bind_le (hs x) _ (co_sum_map_nonneg xs c hc)
        (fun b N' => (le_of_eq (cost_map (xs.filterM p)
          (fun ys => bif b then x :: ys else ys) N')).trans (ih' N')) N
    have h2 := hf x List.mem_cons_self N
    linarith

theorem cost_select {α : Type} (xs : List α) (p : α → Draw Bool) (hs : ∀ x, Seq (p x))
    (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) (hf : ∀ x ∈ xs, ∀ N, costN N (p x) ≤ c x) (N : ℕ) :
    costN N (select xs p) ≤ (xs.map c).sum := by
  rw [do_select_eq]
  exact (le_of_eq (cost_map (xs.filterM p) (fun ys => ys.toFinset) N)).trans
    (cost_filterM xs p hs c hc hf N)

end Forest.Est
