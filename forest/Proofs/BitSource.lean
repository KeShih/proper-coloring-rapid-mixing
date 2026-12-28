import Proofs.BitMore
import Proofs.BitField

/-!
Targets from `PT` facts alone. Give the instance type an encoding with
`enc i = P.input i`. Then exact counting, zero tests, FPTAS, randomized counting and
sampling each follow from one polynomial-time function and a mathematical
specification. The word `Word.unary ⌈1/ε⌉₊` is supplied as an extra argument, so loops of
length polynomial in `1/ε` are available inside `PT`.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I : Type}

@[fun_prop] theorem PT.subtype_val {α β : Type*} [Code α] [Code β] {p : β → Prop}
    {f : α → {b // p b}} (h : PT f) : PT (fun a => (f a).1) := PT.of_enc h fun _ => rfl

section
variable [Code I] {P : Problem I} {ok : I → Prop}

theorem exactCount_of_pt (henc : ∀ i, enc i = P.input i) {f : {i // ok i} → ℚ} (hf : PT f)
    (spec : ∀ i, f i = P.Z i) : exactCount P ok := by
  refine exactCount_of_calc ?_
  have h : Calc (I := {i // ok i}) (fun _ => none) (fun i => (P.input i).length)
      (fun i => raw (P.input i)) (fun i => i) := Calc.recode .self fun i => (henc i).symm
  exact (hf.calc h).congr fun i => spec i

theorem zeroTest_of_pt (henc : ∀ i, enc i = P.input i) {f : {i // ok i} → Bool} (hf : PT f)
    (spec : ∀ i, f i = true ↔ P.Z i = 0) : zeroTest P ok := by
  obtain ⟨M, B, h⟩ := hf.program
  refine ⟨M, B, fun i hi => ?_⟩
  have h1 := h ⟨i, hi⟩ (B.atSize (P.input i).length) [] none
    (by change B.atSize (enc i).length ≤ _; rw [henc])
  have h2 : enc (⟨i, hi⟩ : {i // ok i}) = P.input i := henc i
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : f ⟨i, hi⟩ = decide (P.Z i = 0) := by
    rw [Bool.eq_iff_iff, spec, decide_eq_true_iff]
  exact congrArg (fun b => some [b]) h3

/-- Read `detInput` and write `⌈1/ε⌉₊` in unary. -/
theorem detInput_source (henc : ∀ i, enc i = P.input i) :
    Calc (I := {p : I × ℚ // ok p.1 ∧ unitError p.2}) (fun _ => none)
      (fun p => (detInput (P.input p.1.1) p.1.2).length + ⌈1 / p.1.2⌉₊)
      (fun p => raw (detInput (P.input p.1.1) p.1.2))
      (fun p => ((⟨p.1.1, p.2.1⟩ : {i // ok i}), p.1.2, Word.unary ⌈1 / p.1.2⌉₊)) := by
  have h1 : Calc (I := {p : I × ℚ // ok p.1 ∧ unitError p.2}) (fun _ => none)
      (fun p => (detInput (P.input p.1.1) p.1.2).length + ⌈1 / p.1.2⌉₊)
      (fun p => raw (detInput (P.input p.1.1) p.1.2))
      (fun p => ((⟨p.1.1, p.2.1⟩ : {i // ok i}), p.1.2)) :=
    Calc.recode (.of_le fun i => Nat.le_add_right _ _) fun p => by
      change frame (P.input p.1.1) ++ Bit.rat p.1.2 = frame (enc p.1.1) ++ Bit.rat p.1.2
      rw [henc]
  have h2 : PT (fun ε : ℚ => ⌈1 / ε⌉₊) := by fun_prop
  exact h1.fst.pair (h1.snd.pair ((h2.calc h1.snd).unary (.of_le fun i => Nat.le_add_left _ _)))

theorem fptas_of_pt (henc : ∀ i, enc i = P.input i) {f : {i // ok i} × ℚ × Word → ℚ}
    (hf : PT f) (spec : ∀ (i : {i // ok i}) (ε : ℚ), unitError ε →
      |f (i, ε, Word.unary ⌈1 / ε⌉₊) - P.Z i| ≤ ε * P.Z i) : fptas P ok := by
  classical
  refine fptas_of_calc
    (y := fun i ε => if h : ok i then f (⟨i, h⟩, ε, Word.unary ⌈1 / ε⌉₊) else 0) ?_ ?_
  · intro i hi ε hε
    simp only [hi, dif_pos]
    exact spec ⟨i, hi⟩ ε hε
  · exact (hf.calc (detInput_source henc)).congr fun p => by simp only [p.2.1, dif_pos]

/-- Read `randInput` and write `⌈1/ε⌉₊` in unary. -/
theorem randInput_source (henc : ∀ i, enc i = P.input i) :
    Calc (I := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2}) (fun _ => none)
      (fun p => (randInput (P.input p.1.1) p.1.2.1 p.1.2.2).length + ⌈1 / p.1.2.1⌉₊ +
        precision p.1.2.2)
      (fun p => raw (randInput (P.input p.1.1) p.1.2.1 p.1.2.2))
      (fun p => ((⟨p.1.1, p.2.1⟩ : {i // ok i}), p.1.2.1, p.1.2.2,
        Word.unary ⌈1 / p.1.2.1⌉₊)) := by
  have h0 := Calc.refl (I := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2})
    (orc := fun _ => none) (sz := fun p =>
      (randInput (P.input p.1.1) p.1.2.1 p.1.2.2).length + ⌈1 / p.1.2.1⌉₊ + precision p.1.2.2)
    (u := fun p => raw (randInput (P.input p.1.1) p.1.2.1 p.1.2.2))
    (.of_le fun i => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h1 := Calc.randInput h0 (w := fun p => P.input p.1.1) (ε := fun p => p.1.2.1)
    (δ := fun p => p.1.2.2) fun p => rfl
  have h2 : PT (fun ε : ℚ => ⌈1 / ε⌉₊) := by fun_prop
  have h3 := h1.fst.out (v' := fun p => (⟨p.1.1, p.2.1⟩ : {i // ok i})) fun p => (henc p.1.1).symm
  exact h3.pair (h1.snd.fst.pair (h1.snd.snd.pair ((h2.calc h1.snd.fst).unary
    (.of_le fun i => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))))

/-- Randomized counting. `ℓ` computes a counter for the number of coins, and `F` computes
the estimate from the input, both error parameters, `⌈1/ε⌉₊` in unary, and the coins. -/
theorem randomizedCount_of_pt (henc : ∀ i, enc i = P.input i) {exactZeros : Bool}
    {coinLimit : I → ℚ → ℚ → ℕ → Prop} {ℓ : {i // ok i} × ℚ × ℚ × Word → Word}
    {F : ({i // ok i} × ℚ × ℚ × Word) × Word → ℚ} (hℓ : PT ℓ) (hF : PT F)
    (spec : ∀ (i : {i // ok i}) (ε δ : ℚ), unitError ε → unitError δ →
      let a := (i, ε, δ, Word.unary ⌈1 / ε⌉₊)
      coinLimit i ε δ (ℓ a).len ∧
      (∀ t : Tape (ℓ a).len, 0 ≤ F (a, raw (List.ofFn t)) ∧
        (exactZeros = true → (F (a, raw (List.ofFn t)) = 0 ↔ P.Z i = 0))) ∧
      1 - (δ : ℝ) ≤ chance (fun t : Tape (ℓ a).len =>
        |F (a, raw (List.ofFn t)) - P.Z i| ≤ ε * P.Z i)) :
    randomizedCount P ok exactZeros coinLimit := by
  classical
  let A : (p : I × ℚ × ℚ) → ok p.1 → {i // ok i} × ℚ × ℚ × Word := fun p h =>
    (⟨p.1, h⟩, p.2.1, p.2.2, Word.unary ⌈1 / p.2.1⌉₊)
  have hsrc := randInput_source (ok := ok) henc
  refine randomizedCount_of_calc (b := fun p => if h : ok p.1 then (ℓ (A p h)).len else 0)
    (y := fun p w => if h : ok p.1 then F (A p h, w) else 0) ?_ ?_ ?_ ?_ ?_
  · intro i hi ε δ hε hδ
    simp only [hi, dif_pos]
    exact (spec ⟨i, hi⟩ ε δ hε hδ).1
  · intro i hi ε δ hε hδ
    have key : ∀ b, b = (ℓ (A (i, ε, δ) hi)).len → ∀ t : Tape b,
        0 ≤ F (A (i, ε, δ) hi, raw (List.ofFn t)) ∧
          (exactZeros = true → (F (A (i, ε, δ) hi, raw (List.ofFn t)) = 0 ↔ P.Z i = 0)) := by
      rintro _ rfl
      exact (spec ⟨i, hi⟩ ε δ hε hδ).2.1
    intro t
    have h1 := key _ (dif_pos hi) t
    rwa [dif_pos hi]
  · intro i hi ε δ hε hδ
    have key : ∀ b, b = (ℓ (A (i, ε, δ) hi)).len → 1 - (δ : ℝ) ≤ chance (fun t : Tape b =>
        |F (A (i, ε, δ) hi, raw (List.ofFn t)) - P.Z i| ≤ ε * P.Z i) := by
      rintro _ rfl
      exact (spec ⟨i, hi⟩ ε δ hε hδ).2.2
    have h1 := key (if h : ok i then (ℓ (A (i, ε, δ) h)).len else 0) (dif_pos hi)
    refine h1.trans (le_of_eq ?_)
    congr 1
    funext t
    have e : ∀ w, (if h : ok (i, ε, δ).1 then F (A (i, ε, δ) h, w) else 0) =
        F (A (i, ε, δ) hi, w) := fun w => dif_pos hi
    exact congrArg (fun z : ℚ => |z - P.Z i| ≤ ε * P.Z i) (e _).symm
  · exact ((hℓ.unary_len).calc hsrc).congr fun p => by simp only [p.2.1, dif_pos]; rfl
  · have hsz : PB (fun q : {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2} ×
        Word // q.2.len = if h : ok q.1.1.1 then (ℓ (A q.1.1 h)).len else 0} =>
          (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2).length +
          ⌈1 / q.1.1.1.2.1⌉₊ + precision q.1.1.1.2.2)
        (fun q => size (raw (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2), q.1.2)) := by
      refine (((PB.const 2).mul PB.self).add (((hℓ.calc hsrc).size_out.comap
        fun q : {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2} ×
          Word // q.2.len = if h : ok q.1.1.1 then (ℓ (A q.1.1 h)).len else 0} => q.1.1).add
        (.const 1))).mono fun q => ?_
      have h1 := q.2
      simp only [q.1.1.2.1, dif_pos] at h1
      have h2 : size (raw (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2)) =
        (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2).length := rfl
      have h3 : size (ℓ (A q.1.1.1 q.1.1.2.1)) = (ℓ (A q.1.1.1 q.1.1.2.1)).len := rfl
      rw [size_pair, h2, size_word, h1]
      change _ ≤ 2 * _ + (size (ℓ (A q.1.1.1 q.1.1.2.1)) + 1)
      rw [h3]
      omega
    have h0 := Calc.refl (orc := fun _ => none) hsz
    have h1 := (hsrc.comap fun q : {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧
      unitError p.2.2} × Word // q.2.len = if h : ok q.1.1.1 then (ℓ (A q.1.1 h)).len else 0} =>
        q.1.1)
    refine (hF.calc ((h0.fst.trans h1).pair h0.snd)).congr fun q => ?_
    simp only [q.1.1.2.1, dif_pos]; rfl

end
end Forest.BitLib
