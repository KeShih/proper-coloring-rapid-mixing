import Proofs.BitRand
import Proofs.BitParse

/-!
From `Calc` to the complexity statements of `Targets/Complexity.lean`. Each theorem
turns a uniform computation on the promised instances into the corresponding target.
The source of the computation is the raw input word of the instance.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I : Type}

/-- A bit string regarded as raw data. -/
def raw (x : Bits) : Word := x

@[simp] theorem enc_raw (x : Bits) : enc (raw x) = x := rfl

/-- Equal encodings have equal images, because the machine only sees the encoding. -/
theorem PT.enc_congr {α β : Type*} [Code α] [Code β] {f : α → β} (hf : PT f) {a b : α}
    (h : enc a = enc b) : enc (f a) = enc (f b) := by
  obtain ⟨M, B, hM⟩ := hf.program
  have h1 := hM a (B.atSize (size a)) [] none le_rfl
  have h2 := hM b (B.atSize (size a)) [] none (by rw [size, size, h])
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem enc_nat_injective {m n : ℕ} (h : enc m = enc n) : m = n := by
  have h1 : digits m = digits n := (PT.id.digits).enc_congr h
  rw [← val_digits m, h1, val_digits]

theorem rat_injective : Injective Bit.rat := by
  intro x y h
  have h : enc x = enc y := h
  have h1 := enc_nat_injective (PT.id.den.enc_congr h)
  have h2 := enc_nat_injective (PT.id.num.natAbs.enc_congr h)
  have h3 : [decide (x.num < 0)] = [decide (y.num < 0)] := PT.id.num.int_isNeg.enc_congr h
  have h4 : x.num = y.num := by
    rw [← signed_self x.num, ← signed_self y.num, h2, List.singleton_injective h3]
  exact Rat.ext h4 h1

theorem exactCount_of_calc {P : Problem I} {ok : I → Prop}
    (h : Calc (I := {i // ok i}) (fun _ => none) (fun i => (P.input i).length)
      (fun i => raw (P.input i)) (fun i => P.Z i)) : exactCount P ok := by
  obtain ⟨M, B, h⟩ := h.program
  exact ⟨M, B, fun i hi => h ⟨i, hi⟩ _ [] le_rfl⟩

theorem zeroTest_of_calc {P : Problem I} {ok : I → Prop} {z : I → Bool}
    (hz : ∀ i, ok i → (z i = true ↔ P.Z i = 0))
    (h : Calc (I := {i // ok i}) (fun _ => none) (fun i => (P.input i).length)
      (fun i => raw (P.input i)) (fun i => z i)) : zeroTest P ok := by
  obtain ⟨M, B, h⟩ := h.program
  refine ⟨M, B, fun i hi => (h ⟨i, hi⟩ _ [] le_rfl).trans ?_⟩
  have : z i = decide (P.Z i = 0) := by
    rw [Bool.eq_iff_iff, hz i hi, decide_eq_true_iff]
  exact congrArg (fun b => some [b]) this

/-- Deterministic approximation. The running time may depend polynomially on `1/ε`. -/
theorem fptas_of_calc {P : Problem I} {ok : I → Prop} {y : I → ℚ → ℚ}
    (hy : ∀ i, ok i → ∀ ε, unitError ε → |y i ε - P.Z i| ≤ ε * P.Z i)
    (h : Calc (I := {p : I × ℚ // ok p.1 ∧ unitError p.2}) (fun _ => none)
      (fun p => (detInput (P.input p.1.1) p.1.2).length + ⌈1 / p.1.2⌉₊)
      (fun p => raw (detInput (P.input p.1.1) p.1.2)) (fun p => y p.1.1 p.1.2)) :
    fptas P ok := by
  obtain ⟨M, B, h⟩ := h.program
  exact ⟨M, B, fun i hi ε hε =>
    ⟨y i ε, h ⟨(i, ε), hi, hε⟩ _ [] le_rfl, hy i hi ε hε⟩⟩

theorem coinWord_ofFn {b : ℕ} (t : Tape b) : coinWord b (List.ofFn t) = raw (List.ofFn t) := by
  rw [coinWord, List.take_of_length_le (by simp)]; rfl

/-- Randomized approximation. `b` coins are read first, and `y` is the value computed
from the instance, the two error parameters and the word of coins. -/
theorem randomizedCount_of_calc {P : Problem I} {ok : I → Prop} {exactZeros : Bool}
    {coinLimit : I → ℚ → ℚ → ℕ → Prop} {b : I × ℚ × ℚ → ℕ} {y : I × ℚ × ℚ → Word → ℚ}
    (hlim : ∀ i, ok i → ∀ ε δ, unitError ε → unitError δ → coinLimit i ε δ (b (i, ε, δ)))
    (hall : ∀ i, ok i → ∀ ε δ, unitError ε → unitError δ → ∀ t : Tape (b (i, ε, δ)),
      0 ≤ y (i, ε, δ) (raw (List.ofFn t)) ∧
        (exactZeros = true → (y (i, ε, δ) (raw (List.ofFn t)) = 0 ↔ P.Z i = 0)))
    (hgood : ∀ i, ok i → ∀ ε δ, unitError ε → unitError δ → 1 - (δ : ℝ) ≤
      chance (fun t : Tape (b (i, ε, δ)) =>
        |y (i, ε, δ) (raw (List.ofFn t)) - P.Z i| ≤ ε * P.Z i))
    (hb : Calc (I := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2})
      (fun _ => none)
      (fun p => (randInput (P.input p.1.1) p.1.2.1 p.1.2.2).length + ⌈1 / p.1.2.1⌉₊ +
        precision p.1.2.2)
      (fun p => raw (randInput (P.input p.1.1) p.1.2.1 p.1.2.2))
      (fun p => Word.unary (b p.1)))
    (h : Calc (I := {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2} × Word //
        q.2.len = b q.1.1}) (fun _ => none)
      (fun q => (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2).length +
        ⌈1 / q.1.1.1.2.1⌉₊ + precision q.1.1.1.2.2)
      (fun q => (raw (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2), q.1.2))
      (fun q => y q.1.1.1 q.1.2)) :
    randomizedCount P ok exactZeros coinLimit := by
  let J := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2}
  have h' := h.comap (J := {q : J × Word // q.2.len = (Word.unary (b q.1.1)).len})
    (fun q => ⟨q.1, q.2.trans (Word.len_unary _)⟩)
  obtain ⟨M, B, hB, hM⟩ := Calc.program_coins (F := fun (p : J) w => y p.1 w) hb h'
  refine ⟨M, B, fun i hi ε δ hε hδ => ?_⟩
  have hrun : ∀ t : Tape (b (i, ε, δ)), M.run
      (B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ))
      (randInput (P.input i) ε δ) (List.ofFn t) = some (Bit.rat (y (i, ε, δ) (raw (List.ofFn t)))) := by
    intro t
    have h1 := hM ⟨(i, ε, δ), hi, hε, hδ⟩ _ (List.ofFn t) (by simp) le_rfl
    rw [Word.len_unary, coinWord_ofFn] at h1
    exact h1
  refine ⟨b (i, ε, δ), ?_, hlim i hi ε δ hε hδ, ?_, ?_⟩
  · have := hB ⟨(i, ε, δ), hi, hε, hδ⟩
    rwa [Word.len_unary] at this
  · intro t
    exact ⟨_, hrun t, hall i hi ε δ hε hδ t⟩
  · refine (hgood i hi ε δ hε hδ).trans (le_of_eq ?_)
    congr 1
    funext t
    refine propext ⟨fun h => ⟨_, hrun t, h⟩, ?_⟩
    rintro ⟨z, hz, h⟩
    have e : y (i, ε, δ) (raw (List.ofFn t)) = z :=
      rat_injective (Option.some.inj ((hrun t).symm.trans hz))
    rwa [e]

/-- A deterministic reduction from 3-SAT. The oracle is an index, so queries are made
with `Calc.ask`, `Calc.oracleLoop` or inside the general loops. -/
theorem hard_det_of_calc {P : Problem I} {ok : I → Prop} {a : I → ℝ}
    (hO : ∃ O : Oracle, legalGap P ok a O) {ans : Formula → Oracle → Bool}
    (hans : ∀ φ O, legalGap P ok a O → (ans φ O = true ↔ satisfiable φ))
    (h : Calc (I := {p : Formula × Oracle // legalGap P ok a p.2}) (fun p => some p.1.2)
      (fun p => (formula p.1.1).length) (fun p => RawFormula.mk p.1.1)
      (fun p => ans p.1.1 p.1.2)) :
    hard .deterministic P ok a := by
  classical
  obtain ⟨M, B, h⟩ := h.program
  refine ⟨hO, M, B, fun φ => ?_⟩
  intro w t yes O hl
  refine (h ⟨(φ, O), hl⟩ t [] le_rfl).trans ?_
  have : ans φ O = yes := by
    rw [Bool.eq_iff_iff, hans φ O hl, decide_eq_true_iff]
  exact congrArg (fun b => some [b]) this

/-- An event that depends on the first `b` coins has the same probability on longer tapes. -/
theorem chance_castLE {b t : ℕ} (h : b ≤ t) (E : Tape b → Prop) :
    chance (fun s : Tape t => E (fun i => s (Fin.castLE h i))) = chance E := by
  classical
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold chance
  have key : (Finset.univ.filter fun s : Tape (b + c) => E (fun i => s (Fin.castLE h i))).card =
      (Finset.univ.filter E).card * 2 ^ c := by
    have h1 : (Finset.univ.filter fun s : Tape (b + c) => E (fun i => s (Fin.castLE h i))) =
        ((Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Tape c))).map
          (Fin.appendEquiv b c).toEmbedding := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        Finset.mem_product, and_true]
      rfl
    rw [h1, Finset.card_map, Finset.card_product]
    simp [Tape]
  have h2 : (2 : ℝ) ^ (b + c) = 2 ^ b * 2 ^ c := pow_add _ _ _
  have e : (Finset.univ.filter fun s : Tape (b + c) => E (fun i => s (Fin.castLE h i))).card =
      (Finset.univ.filter E).card * 2 ^ c := key
  convert congrArg (fun n : ℕ => (n : ℝ) / 2 ^ (b + c)) e using 1
  push_cast
  rw [h2, mul_div_mul_right _ _ (by positivity)]

theorem coinWord_take {b t : ℕ} (h : b ≤ t) (s : Tape t) :
    coinWord b (List.ofFn s) = raw (List.ofFn fun i : Fin b => s (Fin.castLE h i)) := by
  refine List.ext_getElem ?_ ?_
  · simp [coinWord, raw]; omega
  · intro i h1 h2
    simp [coinWord, raw]

/-- A randomized reduction from 3-SAT. `b φ` coins are read, and the answer is computed
from the formula, the oracle and the word of coins. -/
theorem hard_rand_of_calc {P : Problem I} {ok : I → Prop} {a : I → ℝ}
    (hO : ∃ O : Oracle, legalGap P ok a O) {b : Formula → ℕ}
    {ans : Formula → Oracle → Word → Bool}
    (hgood : ∀ φ O, legalGap P ok a O → (2 : ℝ) / 3 ≤ chance (fun t : Tape (b φ) =>
      (ans φ O (raw (List.ofFn t)) = true ↔ satisfiable φ)))
    (hb : Calc (I := {p : Formula × Oracle // legalGap P ok a p.2}) (fun p => some p.1.2)
      (fun p => (formula p.1.1).length) (fun p => RawFormula.mk p.1.1)
      (fun p => Word.unary (b p.1.1)))
    (h : Calc (I := {q : {p : Formula × Oracle // legalGap P ok a p.2} × Word //
        q.2.len = b q.1.1.1}) (fun q => some q.1.1.1.2)
      (fun q => (formula q.1.1.1.1).length) (fun q => (RawFormula.mk q.1.1.1.1, q.1.2))
      (fun q => ans q.1.1.1.1 q.1.1.1.2 q.1.2)) :
    hard .randomized P ok a := by
  classical
  let J := {p : Formula × Oracle // legalGap P ok a p.2}
  have h' := h.comap (J := {q : J × Word // q.2.len = (Word.unary (b q.1.1.1)).len})
    (fun q => ⟨q.1, q.2.trans (Word.len_unary _)⟩)
  obtain ⟨M, B, hB, hM⟩ := Calc.program_coins (F := fun (p : J) w => ans p.1.1 p.1.2 w) hb h'
  refine ⟨hO, M, B, fun φ => ?_⟩
  intro w t yes O hl
  let out := fun s : Tape t => M.run t w (List.ofFn s) (some O)
  change (∀ s, ∃ b : Bool, out s = some [b]) ∧
    (2 : ℝ) / 3 ≤ chance (fun s => out s = some [yes])
  have hbt : b φ ≤ t := by
    have := hB ⟨(φ, O), hl⟩
    rwa [Word.len_unary] at this
  have hrun : ∀ s : Tape t, out s =
      some [ans φ O (raw (List.ofFn fun i : Fin (b φ) => s (Fin.castLE hbt i)))] := by
    intro s
    have h1 := hM ⟨(φ, O), hl⟩ t (List.ofFn s) (by simpa using hbt) le_rfl
    rw [Word.len_unary, coinWord_take hbt] at h1
    exact h1
  refine ⟨fun s => ⟨_, hrun s⟩, ?_⟩
  refine (hgood φ O hl).trans (le_of_eq ?_)
  rw [← chance_castLE hbt]
  congr 1
  funext s
  rw [hrun s, eq_iff_iff, Option.some.injEq, List.cons.injEq]
  by_cases hs : satisfiable φ <;> simp [yes, hs]

end Forest.BitLib
