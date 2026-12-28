import Proofs.BitLib

/-!
The exact run equation behind `randomizedCount_of_pt`. One fixed program and one budget
work on every valid instance: for every fuel at least the budget at size
`|randInput| + ⌈1/ε⌉₊ + precision δ` and every coin tape of the length computed by `ℓ`, the
program returns exactly `Bit.rat (F (a, raw coins))`, where
`a = (i, ε, δ, Word.unary ⌈1/ε⌉₊)`. The proof follows `randomizedCount_of_calc` and
`randomizedCount_of_pt`, but keeps the run equation of `Calc.program_coins` instead of
passing to `estimate`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.BitLib
open Bit Function

/-- The run equation established inside `randomizedCount_of_calc`, for every fuel above the
budget and every tape with at least `b` coins. -/
theorem mx_exact_of_calc {I : Type} {P : Problem I} {ok : I → Prop}
    {b : I × ℚ × ℚ → ℕ} {y : I × ℚ × ℚ → Word → ℚ}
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
    ∃ (M : Program) (B : Budget), ∀ i, ok i → ∀ ε δ : ℚ, unitError ε → unitError δ →
      b (i, ε, δ) ≤ B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ∧
      ∀ fuel : ℕ,
        B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ≤ fuel →
        ∀ w : Bits, b (i, ε, δ) ≤ w.length →
          M.run fuel (randInput (P.input i) ε δ) w =
            some (Bit.rat (y (i, ε, δ) (coinWord (b (i, ε, δ)) w))) := by
  let J := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2}
  have h' := h.comap (J := {q : J × Word // q.2.len = (Word.unary (b q.1.1)).len})
    (fun q => ⟨q.1, q.2.trans (Word.len_unary _)⟩)
  obtain ⟨M, B, hB, hM⟩ := Calc.program_coins (F := fun (p : J) w => y p.1 w) hb h'
  refine ⟨M, B, fun i hi ε δ hε hδ => ⟨?_, fun fuel hfuel w hw => ?_⟩⟩
  · have := hB ⟨(i, ε, δ), hi, hε, hδ⟩
    rwa [Word.len_unary] at this
  · have h1 := hM ⟨(i, ε, δ), hi, hε, hδ⟩ fuel w (by rw [Word.len_unary]; exact hw) hfuel
    rw [Word.len_unary] at h1
    exact h1

/-- The strongest form: the number of coins is within the budget, and every tape with at
least that many coins gives `F` on the first `(ℓ a).len` coins. -/
theorem mx_exact_of_pt_tape {I : Type} [Code I] {P : Problem I} {ok : I → Prop}
    (henc : ∀ i, enc i = P.input i)
    {ℓ : {i // ok i} × ℚ × ℚ × Word → Word} {F : ({i // ok i} × ℚ × ℚ × Word) × Word → ℚ}
    (hℓ : PT ℓ) (hF : PT F) :
    ∃ (M : Program) (B : Budget), ∀ (i : I) (hi : ok i) (ε δ : ℚ), unitError ε → unitError δ →
      (ℓ (⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊)).len ≤
        B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ∧
      ∀ fuel : ℕ,
        B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ≤ fuel →
        ∀ w : Bits, (ℓ (⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊)).len ≤ w.length →
          M.run fuel (randInput (P.input i) ε δ) w
            = some (Bit.rat (F ((⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊),
                coinWord (ℓ (⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊)).len w))) := by
  classical
  let A : (p : I × ℚ × ℚ) → ok p.1 → {i // ok i} × ℚ × ℚ × Word := fun p h =>
    (⟨p.1, h⟩, p.2.1, p.2.2, Word.unary ⌈1 / p.2.1⌉₊)
  have hsrc := randInput_source (ok := ok) henc
  have hb : Calc (I := {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2})
      (fun _ => none)
      (fun p => (randInput (P.input p.1.1) p.1.2.1 p.1.2.2).length + ⌈1 / p.1.2.1⌉₊ +
        precision p.1.2.2)
      (fun p => raw (randInput (P.input p.1.1) p.1.2.1 p.1.2.2))
      (fun p => Word.unary ((fun p => if h : ok p.1 then (ℓ (A p h)).len else 0) p.1)) :=
    ((hℓ.unary_len).calc hsrc).congr fun p => by simp only [p.2.1, dif_pos]; rfl
  have hc : Calc (I := {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2} ×
        Word // q.2.len = (fun p => if h : ok p.1 then (ℓ (A p h)).len else 0) q.1.1})
      (fun _ => none)
      (fun q => (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2).length +
        ⌈1 / q.1.1.1.2.1⌉₊ + precision q.1.1.1.2.2)
      (fun q => (raw (randInput (P.input q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2), q.1.2))
      (fun q => (fun p w => if h : ok p.1 then F (A p h, w) else 0) q.1.1.1 q.1.2) := by
    have hsz : PB (fun q : {q : {p : I × ℚ × ℚ // ok p.1 ∧ unitError p.2.1 ∧ unitError p.2.2} ×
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
  obtain ⟨M, B, hM⟩ := mx_exact_of_calc (P := P) (ok := ok)
    (b := fun p => if h : ok p.1 then (ℓ (A p h)).len else 0)
    (y := fun p w => if h : ok p.1 then F (A p h, w) else 0) hb hc
  refine ⟨M, B, fun i hi ε δ hε hδ => ?_⟩
  obtain ⟨hlen, hrun⟩ := hM i hi ε δ hε hδ
  rw [dif_pos hi] at hlen
  refine ⟨hlen, fun fuel hfuel w hw => ?_⟩
  have h1 := hrun fuel hfuel w (by rw [dif_pos hi]; exact hw)
  rw [dif_pos hi, dif_pos hi] at h1
  exact h1

/-- The exact run equation behind `randomizedCount_of_pt`. -/
theorem exact_of_pt {I : Type} [Code I] {P : Problem I} {ok : I → Prop}
    (henc : ∀ i, enc i = P.input i)
    {ℓ : {i // ok i} × ℚ × ℚ × Word → Word} {F : ({i // ok i} × ℚ × ℚ × Word) × Word → ℚ}
    (hℓ : PT ℓ) (hF : PT F) :
    ∃ (M : Program) (B : Budget), ∀ (i : I) (hi : ok i) (ε δ : ℚ), unitError ε → unitError δ →
      ∀ fuel : ℕ, B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ≤ fuel →
        ∀ u : Tape (ℓ (⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊)).len,
          M.run fuel (randInput (P.input i) ε δ) (List.ofFn u)
            = some (Bit.rat (F ((⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊), raw (List.ofFn u)))) := by
  obtain ⟨M, B, hM⟩ := mx_exact_of_pt_tape henc hℓ hF
  refine ⟨M, B, fun i hi ε δ hε hδ fuel hfuel u => ?_⟩
  have h1 := (hM i hi ε δ hε hδ).2 fuel hfuel (List.ofFn u) (by simp)
  rwa [coinWord_ofFn] at h1

/-- The same with the output written as `enc (α := ℚ)`, which is `Bit.rat`. -/
theorem mx_exact_of_pt_enc {I : Type} [Code I] {P : Problem I} {ok : I → Prop}
    (henc : ∀ i, enc i = P.input i)
    {ℓ : {i // ok i} × ℚ × ℚ × Word → Word} {F : ({i // ok i} × ℚ × ℚ × Word) × Word → ℚ}
    (hℓ : PT ℓ) (hF : PT F) :
    ∃ (M : Program) (B : Budget), ∀ (i : I) (hi : ok i) (ε δ : ℚ), unitError ε → unitError δ →
      ∀ fuel : ℕ, B.atSize ((randInput (P.input i) ε δ).length + ⌈1 / ε⌉₊ + precision δ) ≤ fuel →
        ∀ u : Tape (ℓ (⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊)).len,
          M.run fuel (randInput (P.input i) ε δ) (List.ofFn u)
            = some (enc (F ((⟨i, hi⟩, ε, δ, Word.unary ⌈1 / ε⌉₊), raw (List.ofFn u)))) :=
  exact_of_pt henc hℓ hF

end Forest.BitLib
