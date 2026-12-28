import Proofs.BitSource

/-!
Samplers and oracle reductions from `PT` facts. A reduction is a loop with one oracle
query per round. Its state, its queries and its final answer are polynomial-time
functions, and correctness is a statement about the functional specification
`oracleRound` with an arbitrary legal oracle.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I : Type}

open scoped Classical in
/-- Sampling. `ℓ` counts the coins and `F` computes the word of a configuration `x`. -/
theorem sampler_of_pt [Code I] {L : Law I} {input : I → Bits} {ok : I → Prop}
    (henc : ∀ i, enc i = input i) {ℓ : {i // ok i ∧ 0 < L.total i} × ℚ → Word}
    {F : ({i // ok i ∧ 0 < L.total i} × ℚ) × Word → Word} (hℓ : PT ℓ) (hF : PT F)
    (x : (i : {i // ok i ∧ 0 < L.total i}) → ℚ → Word → L.Ω i)
    (hx : ∀ i ξ w, F ((i, ξ), w) = raw (L.code i (x i ξ w)))
    (hinj : ∀ i : {i // ok i ∧ 0 < L.total i}, Injective (L.code i))
    (spec : ∀ (i : {i // ok i ∧ 0 < L.total i}) (ξ : ℚ), unitError ξ →
      (∀ t : Tape (ℓ (i, ξ)).len, 0 < L.weight i (x i ξ (raw (List.ofFn t)))) ∧
      ∀ E : L.Ω i → Prop,
        |chance (fun t : Tape (ℓ (i, ξ)).len => E (x i ξ (raw (List.ofFn t)))) -
          (∑ y : L.Ω i, if E y then (L.weight i y : ℝ) else 0) / (L.total i : ℝ)| ≤ (ξ : ℝ)) :
    sampler L input ok := by
  obtain ⟨M, B, hB, hM⟩ := hℓ.program_coins hF
  refine ⟨M, B, fun i hi h0 => ⟨hinj ⟨i, hi, h0⟩, fun ξ hξ => ?_⟩⟩
  intro w t
  let j : {i // ok i ∧ 0 < L.total i} := ⟨i, hi, h0⟩
  have e1 : enc (j, ξ) = w := by
    change frame (enc i) ++ Bit.rat ξ = frame (input i) ++ Bit.rat ξ
    rw [henc]
  have e2 : B.atSize (size (j, ξ)) ≤ t := by
    rw [size, e1]; exact Budget.atSize_mono B (Nat.le_add_right _ _)
  obtain ⟨h1, h2⟩ := spec j ξ hξ
  have hrun : ∀ s : Tape (ℓ (j, ξ)).len, M.run t w (List.ofFn s) =
      some (L.code i (x j ξ (raw (List.ofFn s)))) := by
    intro s
    have h3 := hM (j, ξ) t (List.ofFn s) none (by simp) e2
    rw [e1, coinWord_ofFn, hx] at h3
    exact h3
  refine ⟨(ℓ (j, ξ)).len, (hB _).trans e2, ?_⟩
  intro out
  refine ⟨fun s => ⟨_, h1 s, hrun s⟩, fun E => ?_⟩
  have h3 := h2 (fun y => E (L.code i y))
  have h4 : (fun s => ∃ y, out s = some y ∧ E y) =
      fun s => E (L.code i (x j ξ (raw (List.ofFn s)))) := by
    funext s
    refine propext ⟨?_, fun h => ⟨_, hrun s, h⟩⟩
    rintro ⟨y, hy, hE⟩
    rwa [Option.some.inj ((hrun s).symm.trans hy)]
  rw [h4]
  exact h3

variable {σ γ : Type*} [Code σ] [Code γ] {P : Problem I} {ok : I → Prop} {a : I → ℝ}

/-- The word asked for the threshold `u` of the instance `w`. -/
theorem enc_gapQuery (w : Bits) (u : ℚ) : enc (raw w, u) = gapQuery w u := rfl

/-- Deterministic reductions from 3-SAT. -/
theorem hard_det_of_pt (hO : ∃ O : Oracle, legalGap P ok a O) {c : RawFormula → Word}
    {s₀ : RawFormula → σ} {q : RawFormula × σ → γ} {upd : RawFormula × σ × Bool → σ}
    {out : RawFormula × σ → Bool} (hc : PT c) (h0 : PT s₀) (hq : PT q) (hupd : PT upd)
    (hout : PT out)
    (hsz : ∃ B : Budget, ∀ (O : Oracle) (φ : RawFormula) (k : ℕ), k ≤ (c φ).len →
      size ((oracleRound q upd O φ)^[k] (s₀ φ)) ≤ B.atSize (size φ))
    (spec : ∀ φ O, legalGap P ok a O →
      (out (φ, (oracleRound q upd O φ)^[(c φ).len] (s₀ φ)) = true ↔ satisfiable φ.formula)) :
    hard .deterministic P ok a := by
  classical
  obtain ⟨M, B, h⟩ := PT.oracle_program hc h0 hq hupd hout hsz
  refine ⟨hO, M, B, fun φ => ?_⟩
  intro w t yes O hl
  refine (h O ⟨φ⟩ t [] le_rfl).trans ?_
  have : out (⟨φ⟩, (oracleRound q upd O ⟨φ⟩)^[(c ⟨φ⟩).len] (s₀ ⟨φ⟩)) = yes := by
    rw [Bool.eq_iff_iff, spec ⟨φ⟩ O hl, decide_eq_true_iff]
  exact congrArg (fun b => some [b]) this

/-- Randomized reductions from 3-SAT. The coins `(ℓ φ).len` are read first and are part of
the input of the loop. -/
theorem hard_rand_of_pt (hO : ∃ O : Oracle, legalGap P ok a O) {ℓ : RawFormula → Word}
    {c : RawFormula × Word → Word} {s₀ : RawFormula × Word → σ}
    {q : (RawFormula × Word) × σ → γ} {upd : (RawFormula × Word) × σ × Bool → σ}
    {out : (RawFormula × Word) × σ → Bool} (hℓ : PT ℓ) (hc : PT c) (h0 : PT s₀) (hq : PT q)
    (hupd : PT upd) (hout : PT out)
    (hsz : ∃ B : Budget, ∀ (O : Oracle) (x : RawFormula × Word) (k : ℕ), k ≤ (c x).len →
      size ((oracleRound q upd O x)^[k] (s₀ x)) ≤ B.atSize (size x))
    (spec : ∀ (φ : RawFormula) (O : Oracle), legalGap P ok a O →
      (2 : ℝ) / 3 ≤ chance (fun t : Tape (ℓ φ).len =>
        (out ((φ, raw (List.ofFn t)), (oracleRound q upd O (φ, raw (List.ofFn t)))^[
          (c (φ, raw (List.ofFn t))).len] (s₀ (φ, raw (List.ofFn t)))) = true ↔
            satisfiable φ.formula))) :
    hard .randomized P ok a := by
  obtain ⟨S, hS⟩ := hsz
  refine hard_rand_of_calc hO (b := fun φ => (ℓ ⟨φ⟩).len)
    (ans := fun φ O w => out ((⟨φ⟩, w), (oracleRound q upd O (⟨φ⟩, w))^[(c (⟨φ⟩, w)).len]
      (s₀ (⟨φ⟩, w)))) (fun φ O hl => spec ⟨φ⟩ O hl) ?_ ?_
  · exact (hℓ.unary_len).calc (Calc.refl .self)
  · let K := {q : {p : Formula × Oracle // legalGap P ok a p.2} × Word //
      q.2.len = (ℓ ⟨q.1.1.1⟩).len}
    have hu : PB (fun q : K => (formula q.1.1.1.1).length)
        (fun q => size (RawFormula.mk q.1.1.1.1, q.1.2)) := by
      refine (((PB.const 2).mul PB.self).add (((hℓ.size_le).comap
        fun q : K => RawFormula.mk q.1.1.1.1).add (.const 1))).mono fun q => ?_
      have h1 := q.2
      have h2 : size (RawFormula.mk q.1.1.1.1) = (formula q.1.1.1.1).length := rfl
      rw [size_pair, h2, size_word, size_word, h1]; omega
    have hloop := Calc.oracleLoop (I := K) (orc := fun q => some q.1.1.1.2)
      (O := fun q => q.1.1.1.2) (fun _ => rfl) hu hc h0 hq hupd
      ((PB.atSize S (hu.comap fun p : {p : K × ℕ // p.2 <
        (c (RawFormula.mk p.1.1.1.1.1, p.1.1.2)).len} => p.1.1)).mono fun p => hS _ _ _ p.2.le)
    exact hout.calc ((Calc.refl hu).pair hloop)

end Forest.BitLib
