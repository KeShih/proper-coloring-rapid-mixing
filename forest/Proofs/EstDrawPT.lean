import Proofs.BitLib
import Targets.Estimator

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.BitLib
open Forest.Estimator

open Bit Function

/-- Running a family of draws on a raw coin word. -/
def drawRun {α β : Type} (d : α → Draw β) : α × Word → Option (β × Word) :=
  fun p => (d p.1).run p.2

/-- A family of draws runs in polynomial time, and every successful run leaves a suffix of
its coin word (draws only consume coins). -/
def PTD {α β : Type} [Code α] [Code β] (d : α → Draw β) : Prop :=
  PT (drawRun d) ∧ ∀ (a : α) (w : Bits) (b : β) (w' : Bits), (d a).run w = some (b, w') → w' <:+ w

theorem dp_bind_run {β γ : Type} (m : Draw β) (g : β → Draw γ) (w : Bits) :
    (m >>= g).run w = (m.run w).elim none (fun q => (g q.1).run q.2) := by
  rw [StateT.run_bind]
  cases m.run w <;> rfl

theorem dp_bind_some {β γ : Type} {m : Draw β} {g : β → Draw γ} {w : Bits} {c : γ}
    {w'' : Bits} (h : (m >>= g).run w = some (c, w'')) :
    ∃ b w', m.run w = some (b, w') ∧ (g b).run w' = some (c, w'') := by
  rw [dp_bind_run] at h
  cases hm : m.run w with
  | none => rw [hm] at h; cases h
  | some q => rw [hm] at h; exact ⟨q.1, q.2, rfl, h⟩

theorem PTD.congr {α β : Type} [Code α] [Code β] {d d' : α → Draw β} (h : PTD d)
    (e : ∀ a w, (d a).run w = (d' a).run w) : PTD d' :=
  ⟨h.1.congr fun p => e p.1 p.2, fun a w b w' hr => h.2 a w b w' ((e a w).trans hr)⟩

theorem PTD.pure {α β : Type} [Code α] [Code β] {g : α → β} (hg : PT g) :
    PTD (fun a => (pure (g a) : Draw β)) := by
  refine ⟨?_, ?_⟩
  · have h : PT (fun p : α × Word => (some (g p.1, p.2) : Option (β × Word))) := by fun_prop
    exact h.congr fun p => rfl
  · intro a w b w' h
    have h' : (some (g a, w) : Option (β × Bits)) = some (b, w') := h
    cases h'
    exact List.suffix_refl _

theorem PTD.toss {α : Type} [Code α] : PTD (fun _ : α => toss) := by
  refine ⟨?_, ?_⟩
  · have h : PT (fun p : α × Word =>
        bif p.2.isNil then (none : Option (Bool × Word)) else some (p.2.hd, p.2.tail)) := by
      fun_prop
    refine h.congr fun p => ?_
    obtain ⟨a, w⟩ := p
    rcases w with _ | ⟨b, w⟩ <;> rfl
  · intro a w b w' h
    rcases w with _ | ⟨c, w⟩
    · cases h
    · have h' : (some (c, w) : Option (Bool × Bits)) = some (b, w') := h
      cases h'
      exact List.suffix_cons _ _

theorem PTD.ite {α β : Type} [Code α] [Code β] {c : α → Prop} [∀ a, Decidable (c a)]
    {d₁ d₂ : α → Draw β} (hc : PT (fun a => decide (c a))) (h₁ : PTD d₁) (h₂ : PTD d₂) :
    PTD (fun a => if c a then d₁ a else d₂ a) := by
  refine ⟨?_, ?_⟩
  · have hc' : PT (fun p : α × Word => decide (c p.1)) := hc.comp (PT.fst PT.id)
    refine (PT.ite hc' h₁.1 h₂.1).congr fun p => ?_
    by_cases hp : c p.1
    · rw [if_pos hp]
      exact (congrArg (fun m : Draw β => m.run p.2) (if_pos hp)).symm
    · rw [if_neg hp]
      exact (congrArg (fun m : Draw β => m.run p.2) (if_neg hp)).symm
  · intro a w b w' h
    by_cases ha : c a
    · simp only [ha, if_true] at h; exact h₁.2 a w b w' h
    · simp only [ha, if_false] at h; exact h₂.2 a w b w' h

theorem PTD.bind {α β γ : Type} [Code α] [Code β] [Code γ] {d : α → Draw β}
    {f : α → β → Draw γ} (hd : PTD d) (hf : PTD (fun p : α × β => f p.1 p.2)) :
    PTD (fun a => d a >>= f a) := by
  refine ⟨?_, ?_⟩
  · have hf' : PT (fun y : (α × Word) × (β × Word) =>
        drawRun (fun p : α × β => f p.1 p.2) ((y.1.1, y.2.1), y.2.2)) :=
      hf.1.comp (g := fun y : (α × Word) × (β × Word) => ((y.1.1, y.2.1), y.2.2)) (by fun_prop)
    have h := PT.option_elim (o := drawRun d) (g := fun _ : α × Word => (none : Option (γ × Word)))
      (f := fun (x : α × Word) (q : β × Word) =>
        drawRun (fun p : α × β => f p.1 p.2) ((x.1, q.1), q.2)) hd.1 (PT.const _) hf'
    refine h.congr fun x => ?_
    obtain ⟨a, w⟩ := x
    exact (dp_bind_run (d a) (f a) w).symm
  · intro a w c w'' h
    obtain ⟨b, w', h1, h2⟩ := dp_bind_some h
    exact (hf.2 (a, b) w' c w'' h2).trans (hd.2 a w b w' h1)

/-- Precomposition with a polynomial-time map of the parameters. -/
theorem dp_comp {α β γ : Type} [Code α] [Code β] [Code γ] {d : α → Draw β} {h : γ → α}
    (hd : PTD d) (hh : PT h) : PTD (fun x => d (h x)) := by
  refine ⟨?_, fun x w b w' hr => hd.2 (h x) w b w' hr⟩
  have h1 := hd.1.comp (g := fun y : γ × Word => (h y.1, y.2)) (by fun_prop)
  exact h1.congr fun y => rfl

/-- Mapping the result with a polynomial-time function of the parameter and the result. -/
theorem dp_map {α β γ : Type} [Code α] [Code β] [Code γ] {d : α → Draw β} {g : α → β → γ}
    (hd : PTD d) (hg : PT (fun p : α × β => g p.1 p.2)) : PTD (fun a => g a <$> d a) := by
  have h := PTD.bind (f := fun a b => (Pure.pure (g a b) : Draw γ)) hd (PTD.pure hg)
  exact h.congr fun a w => by rw [map_eq_bind_pure_comp]; rfl

/-! ### Reading a binary numeral -/

/-- The value of coins read as a binary numeral, most significant first, after `acc`. -/
def dp_val (acc : ℕ) (l : List Bool) : ℕ := l.foldl (fun n b => Nat.bit b n) acc

theorem dp_val_eq (l : List Bool) : ∀ acc, dp_val acc l = acc * 2 ^ l.length + dp_val 0 l := by
  induction l with
  | nil => intro acc; simp [dp_val]
  | cons b l ih =>
    intro acc
    have e1 : dp_val acc (b :: l) = dp_val (Nat.bit b acc) l := rfl
    have e2 : dp_val 0 (b :: l) = dp_val (Nat.bit b 0) l := rfl
    rw [e1, e2, ih, ih (Nat.bit b 0), Nat.bit_val, Nat.bit_val, List.length_cons, pow_succ]
    ring

theorem dp_bits_run (k : ℕ) : ∀ w : Bits, (Estimator.bits k).run w =
    if k ≤ w.length then some (dp_val 0 (w.take k), w.drop k) else none := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    rcases w with _ | ⟨b, w⟩
    · rfl
    · have e : (Estimator.bits (k + 1)).run (b :: w) = ((Estimator.bits k).run w).elim none
          (fun q => some (b.toNat * 2 ^ k + q.1, q.2)) := by
        have e0 : (Estimator.bits (k + 1)).run (b :: w) = (Estimator.bits k >>= fun j =>
            (Pure.pure (b.toNat * 2 ^ k + j) : Draw ℕ)).run w := rfl
        rw [e0, dp_bind_run]
        rfl
      rw [e, ih w]
      by_cases hk : k ≤ w.length
      · have hk' : k + 1 ≤ (b :: w).length := by simp; omega
        rw [if_pos hk, if_pos hk']
        have e1 : dp_val 0 ((b :: w).take (k + 1)) = dp_val (Nat.bit b 0) (w.take k) := rfl
        have e2 : (w.take k).length = k := by simp; omega
        rw [e1, dp_val_eq _ (Nat.bit b 0), e2, Nat.bit_val]
        simp
      · have hk' : ¬ k + 1 ≤ (b :: w).length := by simp; omega
        rw [if_neg hk, if_neg hk']
        rfl

/-- One step of reading a binary numeral: counter, value read so far, remaining coins. -/
def dp_bitsStep (s : ℕ × ℕ × Word) : ℕ × ℕ × Word :=
  bif decide (s.1 = 0) || s.2.2.isNil then s else (s.1 - 1, Nat.bit s.2.2.hd s.2.1, s.2.2.tail)

/-- The result of a numeral read: success iff the counter reached zero. -/
def dp_bitsFin (s : ℕ × ℕ × Word) : Option (ℕ × Word) :=
  bif decide (s.1 = 0) then some (s.2.1, s.2.2) else none

theorem dp_bitsStep_iter (w : Word) : ∀ k acc : ℕ,
    dp_bitsStep^[w.len] (k, acc, w) = if k ≤ w.len then (0, dp_val acc (List.take k w), w.drop k)
      else (k - w.len, dp_val acc w, Word.nil) := by
  induction w using Word.ind with
  | nil => intro k acc; rcases k with _ | k <;> rfl
  | cons b w ih =>
    intro k acc
    rw [Word.len_cons, Function.iterate_succ_apply]
    rcases k with _ | k
    · have hfix : dp_bitsStep (0, acc, w.cons b) = (0, acc, w.cons b) := rfl
      rw [hfix, Function.iterate_fixed hfix, if_pos (Nat.zero_le _)]
      rfl
    · have hstep : dp_bitsStep (k + 1, acc, w.cons b) = (k, Nat.bit b acc, w) := by
        simp [dp_bitsStep]
      rw [hstep, ih]
      by_cases hk : k ≤ w.len
      · rw [if_pos hk, if_pos (by omega)]
        rfl
      · rw [if_neg hk, if_neg (by omega)]
        have e : k + 1 - (w.len + 1) = k - w.len := by omega
        rw [e]
        rfl

theorem dp_bits_fin (k : ℕ) (w : Word) :
    dp_bitsFin (dp_bitsStep^[w.len] (k, 0, w)) = (Estimator.bits k).run w := by
  have h2 := dp_bits_run k w
  rw [dp_bitsStep_iter]
  by_cases hk : k ≤ w.len
  · have hk' : k ≤ List.length w := hk
    rw [if_pos hk]
    rw [if_pos hk'] at h2
    exact h2.symm
  · have hk' : ¬ k ≤ List.length w := hk
    rw [if_neg hk]
    rw [if_neg hk'] at h2
    have : k - w.len ≠ 0 := by omega
    refine Eq.trans ?_ h2.symm
    simp only [dp_bitsFin, this, decide_false, cond_false]
    rfl

theorem dp_bitsStep_size (s : ℕ × ℕ × Word) : size (dp_bitsStep s) ≤ size s + 4 := by
  obtain ⟨c, acc, w⟩ := s
  unfold dp_bitsStep
  rcases Bool.eq_false_or_eq_true (decide (c = 0) || w.isNil) with h | h
  · simp only [h, cond_true]; omega
  · simp only [h, cond_false]
    have h1 := Nat.size_le_size (Nat.sub_le c 1)
    have h2 := natSize_bit w.hd acc
    simp only [size_pair, size_word, size_nat, Word.len_tail]
    omega

theorem PTD.bits {α : Type} [Code α] {k : α → ℕ} (hk : PT k) :
    PTD (fun a => Estimator.bits (k a)) := by
  refine ⟨?_, ?_⟩
  · have hstep : PT (fun s : ℕ × ℕ × Word => dp_bitsStep s) := by
      unfold dp_bitsStep; fun_prop
    have hfin : PT (fun s : ℕ × ℕ × Word => dp_bitsFin s) := by
      unfold dp_bitsFin; fun_prop
    have hk' : PT (fun p : α × Word => k p.1) := hk.comp (PT.fst PT.id)
    have hit := PT.iterate_growth (c := fun p : α × Word => p.2)
      (s₀ := fun p : α × Word => (k p.1, 0, p.2)) (f := fun (_ : α × Word) s => dp_bitsStep s)
      (by fun_prop) (by fun_prop) (hstep.comp (PT.snd PT.id))
      ⟨⟨3, 0⟩, fun _ s => (dp_bitsStep_size s).trans (by simp [Budget.atSize])⟩
    refine (hfin.comp hit).congr fun p => ?_
    exact dp_bits_fin (k p.1) p.2
  · intro a w n w' h
    rw [dp_bits_run] at h
    by_cases hk : k a ≤ w.length
    · rw [if_pos hk] at h
      cases h
      exact List.drop_suffix _ _
    · rw [if_neg hk] at h
      cases h

/-! ### Flags -/

/-- One step of reading a flag: stop once the dyadic interval is on one side of `q`. -/
def dp_flagStep (s : ℚ × Word) : ℚ × Word :=
  bif decide (s.1 ≤ 0) || decide (1 ≤ s.1) || s.2.isNil then s
  else (2 * s.1 - (bif s.2.hd then 1 else 0), s.2.tail)

/-- The decision of a flag after the reading loop. -/
def dp_flagFin (s : ℚ × Word) : Option (Bool × Word) :=
  bif decide (s.1 ≤ 0) then some (false, s.2) else bif decide (1 ≤ s.1) then some (true, s.2)
  else none

theorem dp_flagAux_cons (b : Bool) (w : Word) (q : ℚ) : flagAux (w.cons b) q =
    if q ≤ 0 then some (false, w.cons b) else if 1 ≤ q then some (true, w.cons b)
    else flagAux w (2 * q - (b.toNat : ℚ)) := rfl

theorem dp_flagAux_nil (q : ℚ) : flagAux Word.nil q =
    if q ≤ 0 then some (false, Word.nil) else if 1 ≤ q then some (true, Word.nil) else none := rfl

theorem dp_flagFin_le0 (s : ℚ × Word) (h : s.1 ≤ 0) : dp_flagFin s = some (false, s.2) := by
  simp [dp_flagFin, h]

theorem dp_flagFin_ge1 (s : ℚ × Word) (h0 : ¬ s.1 ≤ 0) (h : 1 ≤ s.1) :
    dp_flagFin s = some (true, s.2) := by
  simp [dp_flagFin, h0, h]

theorem dp_flagFin_mid (s : ℚ × Word) (h0 : ¬ s.1 ≤ 0) (h : ¬ 1 ≤ s.1) : dp_flagFin s = none := by
  simp [dp_flagFin, h0, h]

theorem dp_flag_iter (w : Word) : ∀ q : ℚ,
    dp_flagFin (dp_flagStep^[w.len] (q, w)) = flagAux w q := by
  induction w using Word.ind with
  | nil =>
    intro q
    rw [Word.len_nil, Function.iterate_zero, id]
    by_cases h0 : q ≤ 0
    · rw [dp_flagFin_le0 _ h0]
      exact ((dp_flagAux_nil q).trans (if_pos h0)).symm
    · by_cases h1 : 1 ≤ q
      · rw [dp_flagFin_ge1 _ h0 h1]
        exact ((dp_flagAux_nil q).trans ((if_neg h0).trans (if_pos h1))).symm
      · rw [dp_flagFin_mid _ h0 h1]
        exact ((dp_flagAux_nil q).trans ((if_neg h0).trans (if_neg h1))).symm
  | cons b w ih =>
    intro q
    rw [Word.len_cons, Function.iterate_succ_apply]
    by_cases h0 : q ≤ 0
    · have hfix : dp_flagStep (q, w.cons b) = (q, w.cons b) := by simp [dp_flagStep, h0]
      rw [hfix, Function.iterate_fixed hfix, dp_flagFin_le0 _ h0]
      exact ((dp_flagAux_cons b w q).trans (if_pos h0)).symm
    · by_cases h1 : 1 ≤ q
      · have hfix : dp_flagStep (q, w.cons b) = (q, w.cons b) := by simp [dp_flagStep, h1]
        rw [hfix, Function.iterate_fixed hfix, dp_flagFin_ge1 _ h0 h1]
        exact ((dp_flagAux_cons b w q).trans ((if_neg h0).trans (if_pos h1))).symm
      · have hstep : dp_flagStep (q, w.cons b) = (2 * q - (b.toNat : ℚ), w) := by
          cases b <;> simp [dp_flagStep, h0, h1]
        rw [hstep, ih]
        exact ((dp_flagAux_cons b w q).trans ((if_neg h0).trans (if_neg h1))).symm

theorem dp_den_step (q : ℚ) (b : Bool) : (2 * q - (bif b then 1 else 0 : ℚ)).den ≤ q.den := by
  have h1 := Rat.sub_den_dvd (2 * q) (bif b then 1 else 0)
  have h2 := Rat.mul_den_dvd 2 q
  have hc : (bif b then (1 : ℚ) else 0).den = 1 := by cases b <;> rfl
  have h2' : (2 : ℚ).den = 1 := rfl
  rw [hc, mul_one] at h1
  rw [h2', one_mul] at h2
  exact Nat.le_of_dvd q.den_pos (h1.trans h2)

theorem dp_num_le (q : ℚ) (hq : |q| ≤ 2) : q.num.natAbs ≤ 2 * q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have e := Rat.num_div_den q
  obtain ⟨hl, hu⟩ := abs_le.1 hq
  have h1 : (q.num : ℚ) ≤ 2 * q.den := by
    rw [← e] at hu; rwa [div_le_iff₀ hd] at hu
  have h2 : -(2 * (q.den : ℚ)) ≤ q.num := by
    rw [← e] at hl; rw [le_div_iff₀ hd] at hl; linarith
  have h1' : q.num ≤ 2 * (q.den : ℤ) := by exact_mod_cast h1
  have h2' : -(2 * (q.den : ℤ)) ≤ q.num := by exact_mod_cast h2
  omega

theorem dp_size_rat_le (q : ℚ) (D : ℕ) (hd : q.den ≤ D) (hq : |q| ≤ 2) :
    size q ≤ 4 * D.size + 7 := by
  have h1 := dp_num_le q hq
  have h2 : q.num.natAbs.size ≤ D.size + 2 :=
    (Nat.size_le_size (h1.trans (Nat.mul_le_mul_left 2 hd))).trans
      ((natSize_mul 2 D).trans (by have := natSize_le_self 2; omega))
  have h3 : q.den.size ≤ D.size := Nat.size_le_size hd
  rw [size_rat]; omega

theorem dp_flagStep_size (s : ℚ × Word) (D : ℕ) (hD : s.1.den ≤ D) :
    (dp_flagStep s).1.den ≤ D ∧ size (dp_flagStep s) ≤ size s + (8 * D.size + 15) := by
  obtain ⟨q, w⟩ := s
  by_cases hfix : decide (q ≤ 0) || decide (1 ≤ q) || w.isNil
  · have e : dp_flagStep (q, w) = (q, w) := by simp only [dp_flagStep, hfix, cond_true]
    rw [e]; exact ⟨hD, by omega⟩
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hfix
    obtain ⟨⟨h0, h1⟩, hw⟩ := hfix
    have h0' : ¬ q ≤ 0 := not_le.2 h0
    have h1' : ¬ 1 ≤ q := not_le.2 h1
    have e : dp_flagStep (q, w) = (2 * q - (bif w.hd then 1 else 0), w.tail) := by
      simp only [dp_flagStep, h0', h1', hw, decide_false, Bool.or_false, cond_false]
    rw [e]
    have hden := (dp_den_step q w.hd).trans hD
    have habs : |2 * q - (bif w.hd then 1 else 0 : ℚ)| ≤ 2 := by
      rw [abs_le]; cases w.hd <;> simp <;> constructor <;> linarith
    have hs := dp_size_rat_le _ D hden habs
    refine ⟨hden, ?_⟩
    rw [size_pair, size_pair, size_word, size_word, Word.len_tail]
    omega

theorem PTD.flag {α : Type} [Code α] {p : α → ℚ} (hp : PT p) :
    PTD (fun a => Estimator.flag (p a)) := by
  refine ⟨?_, ?_⟩
  · have hstep : PT (fun s : ℚ × Word => dp_flagStep s) := by
      unfold dp_flagStep; fun_prop
    have hfin : PT (fun s : ℚ × Word => dp_flagFin s) := by
      unfold dp_flagFin; fun_prop
    have hp' : PT (fun x : α × Word => p x.1) := hp.comp (PT.fst PT.id)
    obtain ⟨Bp, hBp⟩ := hp.size_le
    obtain ⟨G, hG⟩ := ((PB.const 8).mul (PB.budget (sz := fun n : ℕ => n) Bp)).add (PB.const 15)
    have hit := PT.iterate_inv (c := fun x : α × Word => x.2)
      (s₀ := fun x : α × Word => (p x.1, x.2)) (f := fun (_ : α × Word) s => dp_flagStep s)
      (fun x s => s.1.den ≤ (p x.1).den) (by fun_prop) (by fun_prop) (hstep.comp (PT.snd PT.id))
      (fun x => le_rfl) (fun x s hs => (dp_flagStep_size s _ hs).1) ⟨G, fun x s hs => ?_⟩
    · refine (hfin.comp hit).congr fun x => ?_
      exact dp_flag_iter x.2 (p x.1)
    · have h1 := (dp_flagStep_size s _ hs).2
      have h2 : (p x.1).den.size ≤ size (p x.1) := by rw [size_rat]; omega
      have h3 := hBp x.1
      have h4 : Bp.atSize (size x.1) ≤ Bp.atSize (size x) :=
        Budget.atSize_mono _ (by rw [size_prod x]; omega)
      have h5 := hG (size x)
      simp only at h5 h3
      omega
  · intro a w b w' h
    have key : ∀ (w : Bits) (q : ℚ) (b : Bool) (w' : Bits),
        flagAux w q = some (b, w') → w' <:+ w := by
      intro w
      induction w with
      | nil =>
        intro q b w' h
        by_cases h0 : q ≤ 0
        · simp [flagAux, h0] at h; rw [← h.2]
        · by_cases h1 : 1 ≤ q
          · simp [flagAux, h0, h1] at h; rw [← h.2]
          · simp [flagAux, h0, h1] at h
      | cons c w ih =>
        intro q b w' h
        by_cases h0 : q ≤ 0
        · simp [flagAux, h0] at h; rw [← h.2]
        · by_cases h1 : 1 ≤ q
          · simp [flagAux, h0, h1] at h; rw [← h.2]
          · simp only [flagAux, h0, h1, if_false] at h
            exact (ih _ _ _ h).trans (List.suffix_cons _ _)
    exact key w (p a) b w' h

/-! ### Monadic folds over lists -/

/-- A run whose remaining coins are viewed as a raw word. -/
def dp_runW {σ : Type} (m : Draw σ) (w : Word) : Option (σ × Word) := m.run w

theorem dp_runW_bind {β γ : Type} (m : Draw β) (g : β → Draw γ) (w : Word) :
    dp_runW (m >>= g) w = (dp_runW m w).elim none (fun q => dp_runW (g q.1) q.2) :=
  dp_bind_run m g w

/-- One step of a monadic left fold, on an explicit coin word. -/
def dp_foldStep {α β σ : Type} (f : α → σ → β → Draw σ) (a : α) (st : Option (σ × Word))
    (b : β) : Option (σ × Word) :=
  st.elim none (fun q => dp_runW (f a q.1 b) q.2)

theorem dp_foldStep_none {α β σ : Type} (f : α → σ → β → Draw σ) (a : α) :
    ∀ l : List β, l.foldl (dp_foldStep f a) none = none := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem dp_foldStep_run {α β σ : Type} (f : α → σ → β → Draw σ) (a : α) :
    ∀ (l : List β) (s : σ) (w : Word),
      l.foldl (dp_foldStep f a) (some (s, w)) = dp_runW (l.foldlM (f a) s) w := by
  intro l
  induction l with
  | nil => intro s w; rfl
  | cons b l ih =>
    intro s w
    rw [List.foldl_cons, List.foldlM_cons, dp_runW_bind]
    show l.foldl (dp_foldStep f a) (dp_runW (f a s b) w) = _
    cases dp_runW (f a s b) w with
    | none => exact dp_foldStep_none f a l
    | some q => exact ih q.1 q.2

theorem dp_foldlM_suffix {β σ : Type} (g : σ → β → Draw σ)
    (hg : ∀ (s : σ) (b : β) (w : Bits) (s' : σ) (w' : Bits), (g s b).run w = some (s', w') →
      w' <:+ w) :
    ∀ (l : List β) (s : σ) (w : Bits) (s' : σ) (w' : Bits),
      (l.foldlM g s).run w = some (s', w') → w' <:+ w := by
  intro l
  induction l with
  | nil =>
    intro s w s' w' h
    have h' : (some (s, w) : Option (σ × Bits)) = some (s', w') := h
    cases h'
    exact List.suffix_refl _
  | cons b l ih =>
    intro s w s' w' h
    rw [List.foldlM_cons] at h
    obtain ⟨s1, w1, h1, h2⟩ := dp_bind_some h
    exact (ih s1 w1 s' w' h2).trans (hg s b w s1 w1 h1)

/-- States reached by a monadic fold satisfy any invariant indexed by the processed prefix. -/
theorem dp_foldlM_reach {β σ : Type} (g : σ → β → Draw σ) (L : List β)
    (Q : List β → σ → Prop)
    (hQ : ∀ (pre : List β) (b : β) (s : σ) (w : Bits) (s' : σ) (w' : Bits), pre ++ [b] <+: L →
      Q pre s → (g s b).run w = some (s', w') → Q (pre ++ [b]) s') :
    ∀ (l pre : List β) (s : σ) (w : Bits) (s' : σ) (w' : Bits), pre ++ l <+: L → Q pre s →
      (l.foldlM g s).run w = some (s', w') → Q (pre ++ l) s' := by
  intro l
  induction l with
  | nil =>
    intro pre s w s' w' _ hq h
    have h' : (some (s, w) : Option (σ × Bits)) = some (s', w') := h
    cases h'
    simpa using hq
  | cons b l ih =>
    intro pre s w s' w' hl hq h
    rw [List.foldlM_cons] at h
    obtain ⟨s1, w1, h1, h2⟩ := dp_bind_some h
    have hb0 : pre ++ [b] <+: pre ++ b :: l := ⟨l, by simp⟩
    have hb : pre ++ [b] <+: L := hb0.trans hl
    have h3 := hQ pre b s w s1 w1 hb hq h1
    have h4 := ih (pre ++ [b]) s1 w1 s' w' (by simpa using hl) h3 h2
    simpa using h4

/-- Monadic left folds whose reachable states are polynomially small. -/
theorem dp_foldlM_core {α β σ : Type} [Code α] [Code β] [Code σ] {xs : α → List β}
    {s₀ : α → σ} {f : α → σ → β → Draw σ} (hxs : PT xs) (h0 : PT s₀)
    (hf : PTD (fun p : α × σ × β => f p.1 p.2.1 p.2.2))
    (hS : ∃ B : Budget, ∀ (a : α) (w : Bits) (l : List β) (s : σ) (w' : Bits), l <+: xs a →
      (l.foldlM (f a) (s₀ a)).run w = some (s, w') → size s ≤ B.atSize (size a + w.length)) :
    PTD (fun a => (xs a).foldlM (f a) (s₀ a)) := by
  obtain ⟨B, hB⟩ := hS
  have hcons : ∀ (a : α) (l : List β) (s : σ) (w : Bits) (s' : σ) (w' : Bits),
      (l.foldlM (f a) s).run w = some (s', w') → w' <:+ w := fun a =>
    dp_foldlM_suffix (f a) (fun s b w s' w' h => hf.2 (a, s, b) w s' w' h)
  refine ⟨?_, fun a w s w' h => hcons a (xs a) (s₀ a) w s w' h⟩
  have hxs' : PT (fun x : α × Word => xs x.1) := hxs.comp (PT.fst PT.id)
  have h0' : PT (fun x : α × Word => (some (s₀ x.1, x.2) : Option (σ × Word))) := by fun_prop
  have hstep : PT (fun y : (α × Word) × Option (σ × Word) × β =>
      dp_foldStep f y.1.1 y.2.1 y.2.2) := by
    have hF : PT (fun z : ((α × Word) × Option (σ × Word) × β) × (σ × Word) =>
        drawRun (fun p : α × σ × β => f p.1 p.2.1 p.2.2) ((z.1.1.1, z.2.1, z.1.2.2), z.2.2)) :=
      hf.1.comp (g := fun z : ((α × Word) × Option (σ × Word) × β) × (σ × Word) =>
        ((z.1.1.1, z.2.1, z.1.2.2), z.2.2)) (by fun_prop)
    have h := PT.option_elim (o := fun y : (α × Word) × Option (σ × Word) × β => y.2.1)
      (g := fun _ => (none : Option (σ × Word)))
      (f := fun (y : (α × Word) × Option (σ × Word) × β) (q : σ × Word) =>
        drawRun (fun p : α × σ × β => f p.1 p.2.1 p.2.2) ((y.1.1, q.1, y.2.2), q.2))
      (by fun_prop) (PT.const _) hF
    exact h.congr fun y => rfl
  obtain ⟨S, hS⟩ := (((PB.const 2).mul (PB.budget (sz := fun x : α × Word => size x) B)).add
    PB.self).add (PB.const 2)
  have hsz : ∃ S : Budget, ∀ (x : α × Word) (l : List β), l <+: xs x.1 →
      size (l.foldl (dp_foldStep f x.1) (some (s₀ x.1, x.2))) ≤ S.atSize (size x) := by
    refine ⟨S, fun x l hl => ?_⟩
    have hSx := hS x
    simp only at hSx
    rw [dp_foldStep_run]
    cases hr : dp_runW (l.foldlM (f x.1) (s₀ x.1)) x.2 with
    | none =>
      have := Budget.atSize_pos S (size x)
      simp only [size_none]; omega
    | some q =>
      obtain ⟨s, w'⟩ := q
      have h1 := hB x.1 x.2 l s w' hl hr
      have h2 := (hcons x.1 l (s₀ x.1) x.2 s w' hr).length_le
      have h5 : size x.2 = List.length x.2 := rfl
      have h3 : B.atSize (size x.1 + List.length x.2) ≤ B.atSize (size x) :=
        Budget.atSize_mono _ (by rw [size_prod x]; omega)
      have h4 : size x.2 ≤ size x := by rw [size_prod x]; omega
      rw [size_some, size_pair, size_word]
      have h6 : w'.len = List.length w' := rfl
      omega
  have hfold := PT.foldl (xs := fun x : α × Word => xs x.1)
    (s₀ := fun x : α × Word => (some (s₀ x.1, x.2) : Option (σ × Word)))
    (f := fun x => dp_foldStep f x.1) hxs' h0' hstep hsz
  exact hfold.congr fun x => dp_foldStep_run f x.1 (xs x.1) (s₀ x.1) x.2

theorem PTD.foldlM {α β σ : Type} [Code α] [Code β] [Code σ] {xs : α → List β} {s₀ : α → σ}
    {f : α → σ → β → Draw σ} (hxs : PT xs) (h0 : PT s₀)
    (hf : PTD (fun p : α × σ × β => f p.1 p.2.1 p.2.2)) (P : α → σ → Prop)
    (hP0 : ∀ a, P a (s₀ a))
    (hP : ∀ a s b w s' w', b ∈ xs a → P a s → (f a s b).run w = some (s', w') → P a s')
    (hg : ∃ B : Budget, ∀ a s, P a s → size s ≤ B.atSize (size a)) :
    PTD (fun a => (xs a).foldlM (f a) (s₀ a)) := by
  obtain ⟨B, hB⟩ := hg
  refine dp_foldlM_core hxs h0 hf ⟨B, fun a w l s w' hl h =>
    (hB a s ?_).trans (Budget.atSize_mono _ (Nat.le_add_right _ _))⟩
  exact dp_foldlM_reach (f a) (xs a) (fun _ s => P a s)
    (fun pre b s w s' w' hpre hs hr => hP a s b w s' w' (hpre.subset (by simp)) hs hr)
    l [] (s₀ a) w s w' (by simpa using hl) (hP0 a) h

theorem dp_map_some {β γ : Type} {m : Draw β} {h : β → γ} {w : Bits} {c : γ} {w' : Bits}
    (hr : (h <$> m).run w = some (c, w')) : ∃ b, m.run w = some (b, w') ∧ c = h b := by
  rw [map_eq_bind_pure_comp] at hr
  obtain ⟨b, w1, h1, h2⟩ := dp_bind_some hr
  have h2' : (some (h b, w1) : Option (γ × Bits)) = some (c, w') := h2
  cases h2'
  exact ⟨b, h1, rfl⟩

theorem dp_size_list_le {γ : Type} [Code γ] (K : ℕ) :
    ∀ l : List γ, (∀ c ∈ l, size c ≤ K) → size l ≤ l.length * (2 * K + 3) + 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons c l ih =>
    intro h
    have h1 := size_cons_le c l
    have h2 := h c (by simp)
    have h3 := ih fun x hx => h x (by simp [hx])
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem PTD.mapM {α β γ : Type} [Code α] [Code β] [Code γ] {xs : α → List β}
    {f : α → β → Draw γ} (hxs : PT xs) (hf : PTD (fun p : α × β => f p.1 p.2))
    (hsz : ∃ B : Budget, ∀ a, ∀ b ∈ xs a, ∀ w c w', (f a b).run w = some (c, w') →
      size c ≤ B.atSize (size a)) :
    PTD (fun a => (xs a).mapM (f a)) := by
  obtain ⟨B, hB⟩ := hsz
  have hg : PTD (fun p : α × List γ × β => (fun x => x :: p.2.1) <$> f p.1 p.2.2) :=
    dp_map (d := fun p : α × List γ × β => f p.1 p.2.2)
      (g := fun (p : α × List γ × β) (c : γ) => c :: p.2.1)
      (dp_comp (h := fun p : α × List γ × β => (p.1, p.2.2)) hf (by fun_prop)) (by fun_prop)
  obtain ⟨Bx, hBx⟩ := hxs.size_le
  obtain ⟨S, hS⟩ := ((PB.budget (sz := fun a : α => size a) Bx).mul
    (((PB.const 2).mul (PB.budget B)).add (PB.const 3))).add (PB.const 1)
  have hcore : PTD (fun a => (xs a).foldlM (fun acc b => (fun x => x :: acc) <$> f a b) []) := by
    refine dp_foldlM_core (s₀ := fun _ => ([] : List γ)) hxs (PT.const _) hg
      ⟨S, fun a w l s w' hl h => ?_⟩
    have hq := dp_foldlM_reach (fun acc b => (fun x => x :: acc) <$> f a b) (xs a)
      (fun pre acc => acc.length = pre.length ∧ ∀ c ∈ acc, size c ≤ B.atSize (size a))
      (fun pre b acc w acc' w' hpre hacc hr => by
        obtain ⟨c, hc, rfl⟩ := dp_map_some hr
        refine ⟨by simp [hacc.1], fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hB a b (hpre.subset (by simp)) w x w' hc
        · exact hacc.2 x hx)
      l [] [] w s w' (by simpa using hl) ⟨rfl, by simp⟩ h
    have h1 := dp_size_list_le (B.atSize (size a)) s hq.2
    have h2 : s.length ≤ size (xs a) := by
      rw [hq.1]; simpa using hl.length_le.trans (length_le_size (xs a))
    have h3 := hBx a
    have h4 := hS a
    simp only at h3 h4
    have h5 := Nat.mul_le_mul_right (2 * B.atSize (size a) + 3) (h2.trans h3)
    exact (show size s ≤ S.atSize (size a) by omega).trans
      (Budget.atSize_mono _ (Nat.le_add_right _ _))
  have h := dp_map (g := fun (_ : α) (acc : List γ) => acc.reverse) hcore (by fun_prop)
  exact h.congr fun a w => by rw [List.mapM_eq_reverse_foldlM_cons]

theorem dp_filterAuxM_eq {β : Type} (p : β → Draw Bool) : ∀ (l acc : List β),
    List.filterAuxM p l acc =
      l.foldlM (fun acc b => p b >>= fun t => (Pure.pure (cond t (b :: acc) acc) : Draw (List β)))
        acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons b l ih =>
    intro acc
    rw [List.filterAuxM.eq_2, List.foldlM_cons, bind_assoc]
    refine congrArg (fun g => p b >>= g) (funext fun t => ?_)
    rw [pure_bind, ih]

theorem PTD.filterM {α β : Type} [Code α] [Code β] {xs : α → List β}
    {p : α → β → Draw Bool} (hxs : PT xs) (hp : PTD (fun q : α × β => p q.1 q.2)) :
    PTD (fun a => (xs a).filterM (p a)) := by
  have hstep : PTD (fun q : α × List β × β => p q.1 q.2.2 >>= fun t =>
      (Pure.pure (cond t (q.2.2 :: q.2.1) q.2.1) : Draw (List β))) :=
    PTD.bind (f := fun (q : α × List β × β) (t : Bool) =>
        (Pure.pure (cond t (q.2.2 :: q.2.1) q.2.1) : Draw (List β)))
      (dp_comp (h := fun q : α × List β × β => (q.1, q.2.2)) hp (by fun_prop))
      (PTD.pure (by fun_prop))
  obtain ⟨Bx, hBx⟩ := hxs.size_le
  have hcore : PTD (fun a => (xs a).foldlM (fun acc b => p a b >>= fun t =>
      (Pure.pure (cond t (b :: acc) acc) : Draw (List β))) []) := by
    refine dp_foldlM_core (s₀ := fun _ => ([] : List β)) hxs (PT.const _) hstep
      ⟨Bx, fun a w l s w' hl h => ?_⟩
    have hq := dp_foldlM_reach (fun acc b => p a b >>= fun t =>
        (Pure.pure (cond t (b :: acc) acc) : Draw (List β))) (xs a)
      (fun pre acc => acc.reverse.Sublist pre)
      (fun pre b acc w acc' w' _ hacc hr => by
        obtain ⟨t, w1, _, h2⟩ := dp_bind_some hr
        have h2' : (some (cond t (b :: acc) acc, w1) : Option (List β × Bits)) =
          some (acc', w') := h2
        cases h2'
        cases t
        · exact hacc.trans (List.sublist_append_left pre [b])
        · simpa using hacc.append (List.Sublist.refl [b]))
      l [] [] w s w' (by simpa using hl) (by simp) h
    have h1 : size s ≤ size l := by
      rw [← size_perm (List.reverse_perm s)]
      exact size_sublist (by simpa using hq)
    have h2 := size_sublist hl.sublist
    have h3 := hBx a
    simp only at h3
    exact (show size s ≤ Bx.atSize (size a) by omega).trans
      (Budget.atSize_mono _ (Nat.le_add_right _ _))
  have h := PTD.bind (f := fun (_ : α) (acc : List β) => (Pure.pure acc.reverse : Draw (List β)))
    hcore (PTD.pure (by fun_prop))
  exact h.congr fun a w => by
    show _ = (List.filterAuxM (p a) (xs a) [] >>= fun as => Pure.pure as.reverse).run w
    rw [dp_filterAuxM_eq]

/-! ### Finite sets -/

/-- The key of a raw word: the number with binary digits `w ++ [true]`. It is injective. -/
def dp_key (w : Word) : ℕ := (w.append (Word.nil.cons true)).val

/-- Raw words ordered by key. -/
def dp_wle (u v : Word) : Prop := dp_key u ≤ dp_key v

instance dp_wle_dec : DecidableRel dp_wle := fun u v => Nat.decLe (dp_key u) (dp_key v)
instance dp_wle_trans : IsTrans Word dp_wle := ⟨fun _ _ _ h h' => le_trans h h'⟩
instance dp_wle_total : Std.Total dp_wle := ⟨fun u v => le_total (dp_key u) (dp_key v)⟩
instance dp_wle_antisymm : Std.Antisymm dp_wle :=
  ⟨fun u v h h' => (Word.eq_iff u v).2 (le_antisymm h h')⟩

/-- A finite set is encoded as the list of the words of its elements, without repetition and
in increasing key order. Equal sets have equal codes, for every element type. -/
instance dp_instCodeFinset {β : Type*} [Code β] : Code (Finset β) :=
  ⟨fun s => enc ((s.image (fun x => BitLib.word x)).sort dp_wle)⟩

/-- Insert a word into a sorted list of distinct words. -/
def dp_ins (acc : List Word) (u : Word) : List Word :=
  bif acc.any (fun v => decide (v = u)) then acc else acc.orderedInsert dp_wle u

/-- The code of the finite set of the entries of a list. -/
def dp_sortWords {β : Type*} [Code β] (l : List β) : List Word :=
  (l.map (fun x => BitLib.word x)).foldl dp_ins []

theorem dp_ins_spec (ws : List Word) : ∀ acc : List Word, acc.Pairwise dp_wle → acc.Nodup →
    (ws.foldl dp_ins acc).Pairwise dp_wle ∧ (ws.foldl dp_ins acc).Nodup ∧
    ∀ u, u ∈ ws.foldl dp_ins acc ↔ u ∈ acc ∨ u ∈ ws := by
  induction ws with
  | nil => intro acc h1 h2; exact ⟨h1, h2, fun u => by simp⟩
  | cons u ws ih =>
    intro acc h1 h2
    rw [List.foldl_cons]
    by_cases hu : u ∈ acc
    · have hany : acc.any (fun v => decide (v = u)) = true :=
        List.any_eq_true.2 ⟨u, hu, decide_eq_true rfl⟩
      have e : dp_ins acc u = acc := by simp only [dp_ins, hany, cond_true]
      rw [e]
      obtain ⟨r1, r2, r3⟩ := ih acc h1 h2
      refine ⟨r1, r2, fun v => ?_⟩
      rw [r3, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hu
        · exact Or.inr h
    · have hany : acc.any (fun v => decide (v = u)) = false := by
        rw [← Bool.not_eq_true, List.any_eq_true]
        rintro ⟨v, hv, hvu⟩
        exact hu (of_decide_eq_true hvu ▸ hv)
      have e : dp_ins acc u = acc.orderedInsert dp_wle u := by
        simp only [dp_ins, hany, cond_false]
      rw [e]
      have hp := List.perm_orderedInsert dp_wle u acc
      obtain ⟨r1, r2, r3⟩ := ih _ (List.Pairwise.orderedInsert u acc h1)
        (hp.nodup_iff.2 (List.nodup_cons.2 ⟨hu, h2⟩))
      refine ⟨r1, r2, fun v => ?_⟩
      rw [r3, hp.mem_iff, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h

theorem dp_sortWords_eq {β : Type*} [Code β] [DecidableEq β] (l : List β) :
    dp_sortWords l = (l.toFinset.image (fun x => BitLib.word x)).sort dp_wle := by
  obtain ⟨r1, r2, r3⟩ := dp_ins_spec (l.map (fun x => BitLib.word x)) [] List.Pairwise.nil
    List.nodup_nil
  refine List.Perm.eq_of_pairwise' r1 (Finset.pairwise_sort _ _)
    ((List.perm_ext_iff_of_nodup r2 (Finset.sort_nodup _ _)).2 fun u => ?_)
  rw [r3, Finset.mem_sort]
  simp

theorem dp_sortWords_pt {β : Type*} [Code β] : PT (fun l : List β => dp_sortWords l) := by
  have hm : PT (fun l : List β => l.map (fun x => BitLib.word x)) :=
    PT.map (xs := fun l : List β => l) (f := fun (_ : List β) (x : β) => BitLib.word x) PT.id
      (by fun_prop)
  have hkey : PT (fun w : Word => dp_key w) := by unfold dp_key; fun_prop
  have hr : PT (fun q : Word × Word => decide (dp_wle q.1 q.2)) :=
    PT.dec_congr (p := fun q : Word × Word => dp_key q.1 ≤ dp_key q.2)
      (PT.dec_le (hkey.comp (PT.fst PT.id)) (hkey.comp (PT.snd PT.id))) (fun _ => Iff.rfl)
  have hins : PT (fun p : List β × List Word × Word => dp_ins p.2.1 p.2.2) := by
    have hany : PT (fun p : List β × List Word × Word => p.2.1.any (fun v => decide (v = p.2.2))) :=
      PT.any (xs := fun p : List β × List Word × Word => p.2.1)
        (p := fun (p : List β × List Word × Word) (v : Word) => decide (v = p.2.2)) (by fun_prop)
        (PT.wdec_eq (by fun_prop) (by fun_prop))
    have hoi : PT (fun p : List β × List Word × Word => p.2.1.orderedInsert dp_wle p.2.2) :=
      (PT.orderedInsert dp_wle hr).comp (g := fun p : List β × List Word × Word => (p.2.1, p.2.2))
        (by fun_prop)
    have h := PT.cond hany (PT.fst (PT.snd PT.id)) hoi
    exact h.congr fun p => rfl
  obtain ⟨Bm, hBm⟩ := hm.size_le
  obtain ⟨G, hG⟩ := (PB.budget (sz := fun n : ℕ => n) Bm).add (PB.const 1)
  refine PT.foldl_growth (xs := fun l : List β => l.map (fun x => BitLib.word x))
    (s₀ := fun _ => ([] : List Word)) (f := fun (_ : List β) acc u => dp_ins acc u) hm
    (PT.const _) hins ⟨G, fun l acc u hu => ?_⟩
  have h1 := hBm l
  have h2 := hG (size l)
  have h3 := size_elem_le hu
  simp only at h1 h2
  by_cases hm' : acc.any (fun v => decide (v = u)) = true
  · have e : dp_ins acc u = acc := by simp only [dp_ins, hm', cond_true]
    rw [e]; omega
  · have e : dp_ins acc u = acc.orderedInsert dp_wle u := by
      simp only [dp_ins, Bool.not_eq_true] at hm' ⊢; simp only [hm', cond_false]
    rw [e, size_perm (List.perm_orderedInsert dp_wle u acc)]
    have h4 := size_cons_le u acc
    omega

theorem dp_toFinset_pt {β : Type*} [Code β] [DecidableEq β] :
    PT (fun l : List β => l.toFinset) :=
  PT.of_enc dp_sortWords_pt fun l => by
    show enc (dp_sortWords l) = enc ((l.toFinset.image (fun x => BitLib.word x)).sort dp_wle)
    rw [dp_sortWords_eq]

theorem PTD.select {α β : Type} [Code α] [Code β] {xs : α → List β}
    {p : α → β → Draw Bool} (hxs : PT xs) (hp : PTD (fun q : α × β => p q.1 q.2)) :
    PTD (fun a => Estimator.select (xs a) (p a)) := by
  have h := PTD.bind (f := fun (_ : α) (ys : List β) => (Pure.pure ys.toFinset : Draw (Finset β)))
    (PTD.filterM hxs hp) (PTD.pure (dp_toFinset_pt.comp (PT.snd PT.id)))
  exact h.congr fun a w => rfl

/-! ### Smoke tests -/

/-- Reading a `k`-bit numeral and then one more coin. -/
example : PTD (fun k : ℕ =>
    (do let a ← Estimator.bits k; let b ← Estimator.toss; return (a, b) : Draw (ℕ × Bool))) :=
  PTD.bind (d := fun k : ℕ => Estimator.bits k)
    (f := fun (_ : ℕ) (a : ℕ) => (do let b ← Estimator.toss; return (a, b) : Draw (ℕ × Bool)))
    (PTD.bits PT.id)
    (PTD.bind (d := fun _ : ℕ × ℕ => Estimator.toss)
      (f := fun (p : ℕ × ℕ) (b : Bool) => (Pure.pure (p.2, b) : Draw (ℕ × Bool)))
      PTD.toss (PTD.pure (by fun_prop)))

/-- A selection by parameter-dependent flags. -/
example : PTD (fun xs : List ℕ =>
    Estimator.select xs (fun x : ℕ => Estimator.flag (1 / ((x : ℚ) + 2)))) :=
  PTD.select PT.id (PTD.flag (p := fun q : List ℕ × ℕ => 1 / ((q.2 : ℚ) + 2)) (by fun_prop))

/-- A map and a fold over a list, with a branch. -/
example : PTD (fun xs : List ℕ => xs.mapM (fun x : ℕ =>
    if x = 0 then Estimator.toss else Estimator.flag (1 / (x : ℚ)))) := by
  have hc : PT (fun q : List ℕ × ℕ => decide (q.2 = 0)) := by fun_prop
  have hf : PTD (fun q : List ℕ × ℕ =>
      if q.2 = 0 then Estimator.toss else Estimator.flag (1 / (q.2 : ℚ))) :=
    PTD.ite (c := fun q : List ℕ × ℕ => q.2 = 0) hc PTD.toss
      (PTD.flag (p := fun q : List ℕ × ℕ => 1 / (q.2 : ℚ)) (by fun_prop))
  exact PTD.mapM (xs := fun xs : List ℕ => xs)
    (f := fun (_ : List ℕ) (x : ℕ) => if x = 0 then Estimator.toss else
      Estimator.flag (1 / (x : ℚ))) PT.id hf
    ⟨⟨0, 0⟩, fun (_ : List ℕ) (_ : ℕ) _ (_ : Bits) (_ : Bool) (_ : Bits) _ => by
      simp [Budget.atSize]⟩

example : PTD (fun xs : List ℕ => xs.foldlM (fun (s : Bool) (_ : ℕ) =>
    (do let b ← Estimator.toss; return Bool.xor s b : Draw Bool)) false) :=
  PTD.foldlM (s₀ := fun _ => false) PT.id (PT.const _)
    (PTD.bind (d := fun _ : List ℕ × Bool × ℕ => Estimator.toss)
      (f := fun (p : List ℕ × Bool × ℕ) (b : Bool) => (Pure.pure (Bool.xor p.2.1 b) : Draw Bool))
      PTD.toss (PTD.pure (by fun_prop)))
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    ⟨⟨0, 0⟩, fun _ _ _ => by simp [Budget.atSize]⟩

end Forest.BitLib
