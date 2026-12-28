import Proofs.BitPT

/-!
Coins and oracles. `Calc.program_coins` first reads `ℓ i` coins into a register and
then runs a deterministic computation on the input and the word of coins.
`Calc.oracleLoop` and `PT.oracle_program` treat loops with one query per round.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {I α β γ δ σ : Type*} [Code α] [Code β] [Code γ] [Code δ] [Code σ]
variable {orc : I → Option Oracle} {sz : I → ℕ}

/-- The first `k` coins, as a raw word. -/
def coinWord (k : ℕ) (w : Bits) : Word := List.take k w

theorem coinWord_len {k : ℕ} {w : Bits} (h : k ≤ w.length) : (coinWord k w).len = k := by
  simp only [coinWord, Word.len, List.length_take]; omega

theorem run_coins {O : Option Oracle} (x : Bits) : ∀ (l u w m : Bits), u.length = l.length →
    Run O (.loop 3 (.coin 1) (.coin 1)) (st 0 x m [] l) (u ++ w) (3 * l.length + 1)
      (st 0 x (u.reverse ++ m) [] []) w := by
  intro l
  induction l with
  | nil =>
    intro u w m h
    obtain rfl : u = [] := by simpa using h
    exact Run.loopE (st_3 ..)
  | cons b l ih =>
    intro u w m h
    match u, h with
    | c :: u, h =>
      have h' : u.length = l.length := by simpa using h
      have e : (c :: u).reverse ++ m = u.reverse ++ (c :: m) := by simp
      rw [e]
      have h1 : Run O (.coin 1) (st 0 x m [] l) (c :: u ++ w) 1 (st 0 x (c :: m) [] l) (u ++ w) :=
        Run.coin.cast (by rw [st_1 0, st_u1 0])
      cases b with
      | false =>
        exact (Run.loopF (st_3 ..) (by rw [st_u3 0]; exact h1) (ih u w (c :: m) h')).le
          (by simp only [List.length_cons]; omega)
      | true =>
        exact (Run.loopT (st_3 ..) (by rw [st_u3 0]; exact h1) (ih u w (c :: m) h')).le
          (by simp only [List.length_cons]; omega)

/-- Read as many coins as the framed first component of the main register has symbols. -/
def readCoins : Cmd :=
  unframe ;; .loop 3 (.coin 1) (.coin 1) ;; movc 1 0 2 ;; .push 0 false ;; mov 2 0

theorem run_readCoins {O : Option Oracle} (l y u w : Bits) (h : u.length = l.length) :
    Run O readCoins (init (frame l ++ y)) (u ++ w) (24 * l.length + 14)
      (init (frame u ++ y)) w := by
  refine (Run.seq (run_unframe l y _) (.seq (run_coins y l.reverse u w []
    ?_) (.seq (Run.cast (s'' := st 0 (u ++ y) [] (List.replicate u.length true) [])
      (run_movc (by omega) (by omega) (by omega) _ _) ?_)
    (.seq (Run.push.cast (s'' := st 0 (false :: (u ++ y)) []
      (List.replicate u.length true) []) ?_)
      (Run.cast (run_mov (by omega) _ _) ?_))))).le ?_
  · simpa using h
  · rw [st_1 0, st_2 0, st_0, st_u1 0, st_u0, st_u2 0]
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse]
  · rw [st_0, st_u0]
  · rw [st_2 0, st_0, st_u2 0, st_u0, init_eq_st 0]
    simp [frame]
  · rw [st_1 0, st_2 0]
    simp only [List.length_reverse, List.append_nil, List.length_replicate]
    omega

/-- Read `(ℓ i).len` coins, then compute deterministically from the input and these coins.
The program works on every longer tape and ignores the rest of it. -/
theorem Calc.program_coins {u : I → α} {ℓ : I → Word} {F : I → Word → β}
    (hℓ : Calc orc sz u ℓ)
    (hF : Calc (I := {p : I × Word // p.2.len = (ℓ p.1).len}) (fun p => orc p.1.1)
      (fun p => sz p.1.1) (fun p => (u p.1.1, p.1.2)) (fun p => F p.1.1 p.1.2)) :
    ∃ (M : Program) (B : Budget), (∀ i, (ℓ i).len ≤ B.atSize (sz i)) ∧
      ∀ (i : I) (t : ℕ) (w : Bits), (ℓ i).len ≤ w.length → B.atSize (sz i) ≤ t →
        M.run t (enc (u i)) w (orc i) = some (enc (F i (coinWord (ℓ i).len w))) := by
  have hsz : PB (fun p : {p : I × Word // p.2.len = (ℓ p.1).len} => sz p.1.1)
      (fun p => size (p.1.2, u p.1.1)) := by
    refine (((PB.const 2).mul (hℓ.size_out.comap
      fun p : {p : I × Word // p.2.len = (ℓ p.1).len} => p.1.1)).add
      ((hℓ.size_in.comap fun p : {p : I × Word // p.2.len = (ℓ p.1).len} => p.1.1).add
      (.const 1))).mono fun p => ?_
    rw [size_pair, size_word, size_word, p.2]; omega
  have h0 := Calc.refl (orc := fun p : {p : I × Word // p.2.len = (ℓ p.1).len} => orc p.1.1) hsz
  obtain ⟨_, c, C, hc⟩ := (h0.snd.pair h0.fst).trans hF
  obtain ⟨_, a, A, ha⟩ := hℓ.pair (Calc.refl hℓ.size_in)
  obtain ⟨B, hB⟩ : PB sz (fun i => (A.atSize (sz i) + ((24 * (ℓ i).len + 14) + C.atSize (sz i)))
      + 1 + (ℓ i).len) :=
    (((PB.budget A).add ((((PB.const 24).mul hℓ.size_out).add (.const 14)).add
      (PB.budget C))).add (.const 1)).add hℓ.size_out
  simp only at hB
  refine ⟨(a ;; readCoins ;; c).program, B, fun i => by have := hB i; omega, ?_⟩
  intro i t w hw ht
  have e : w.take (ℓ i).len ++ w.drop (ℓ i).len = w := List.take_append_drop _ _
  have h1 := ha i w
  have h2 := run_readCoins (O := orc i) (enc (ℓ i)) (enc (u i)) (w.take (ℓ i).len)
    (w.drop (ℓ i).len) (coinWord_len hw)
  rw [e] at h2
  have h3 := hc ⟨(i, coinWord (ℓ i).len w), coinWord_len hw⟩ (w.drop (ℓ i).len)
  exact (Run.seq h1 (.seq h2 h3)).program (by
    have h4 := hB i
    have h5 : (enc (ℓ i)).length = (ℓ i).len := rfl
    simp only [h5]; omega)

theorem PT.program_coins {ℓ : α → Word} {F : α × Word → β} (hℓ : PT ℓ) (hF : PT F) :
    ∃ (M : Program) (B : Budget), (∀ a, (ℓ a).len ≤ B.atSize (size a)) ∧
      ∀ (a : α) (t : ℕ) (w : Bits) (O : Option Oracle), (ℓ a).len ≤ w.length →
        B.atSize (size a) ≤ t →
        M.run t (enc a) w O = some (enc (F (a, coinWord (ℓ a).len w))) := by
  have hsz : PB (fun p : {p : (Option Oracle × α) × Word // p.2.len = (ℓ p.1.2).len} =>
      size p.1.1.2) (fun p => size (p.1.1.2, p.1.2)) := by
    refine (((PB.const 2).mul PB.self).add ((hℓ.size_le.comap
      fun p : {p : (Option Oracle × α) × Word // p.2.len = (ℓ p.1.2).len} => p.1.1.2).add
      (.const 1))).mono fun p => ?_
    rw [size_pair, size_word, size_word, p.2]; omega
  obtain ⟨M, B, h, h'⟩ := Calc.program_coins (I := Option Oracle × α) (orc := Prod.fst)
    (sz := fun i => size i.2) (u := Prod.snd) (F := fun i w => F (i.2, w)) hℓ
    (hF.calc (Calc.refl hsz))
  exact ⟨M, B, fun a => h (none, a), fun a t w O hw ht => h' (O, a) t w hw ht⟩

/-- A loop with one oracle query per round. From the input `a` and the state `s` the
query is the word of `q (a, s)`, and `upd (a, s, answer)` is the next state. -/
def oracleRound (q : α × σ → γ) (upd : α × σ × Bool → σ) (O : Oracle) (a : α) (s : σ) : σ :=
  upd (a, s, O (enc (q (a, s))))

theorem Calc.oracleLoop {u : I → α} {O : I → Oracle} {c : α → Word} {s₀ : α → σ}
    {q : α × σ → γ} {upd : α × σ × Bool → σ} (hO : ∀ i, orc i = some (O i))
    (hu : PB sz (fun i => size (u i)))
    (hc : PT c) (h0 : PT s₀) (hq : PT q) (hupd : PT upd)
    (hsz : PB (fun p : {p : I × ℕ // p.2 < (c (u p.1)).len} => sz p.1.1)
      (fun p => size ((oracleRound q upd (O p.1.1) (u p.1.1))^[p.1.2] (s₀ (u p.1.1))))) :
    Calc orc sz u (fun i => (oracleRound q upd (O i) (u i))^[(c (u i)).len] (s₀ (u i))) := by
  have hid := Calc.refl (orc := orc) hu
  let J := {p : I × ℕ // p.2 < (c (u p.1)).len}
  have hin : PB (fun p : J => sz p.1.1) (fun p => size (u p.1.1,
      (oracleRound q upd (O p.1.1) (u p.1.1))^[p.1.2] (s₀ (u p.1.1)))) := by
    refine (((PB.const 2).mul (hu.comap fun p : J => p.1.1)).add
      (hsz.add (.const 1))).mono fun p => ?_
    rw [size_pair]; omega
  have hin' := Calc.refl (orc := fun p : J => orc p.1.1) hin
  have hstep := hupd.calc (hin'.fst.pair (hin'.snd.pair
    ((hq.calc hin').ask (fun p => O p.1.1) fun p => hO _)))
  suffices h : Calc orc sz u (fun i => (u i, (oracleRound q upd (O i) (u i))^[(c (u i)).len]
      (s₀ (u i)))) from h.snd
  refine Calc.iterate (s := fun i k => (u i, (oracleRound q upd (O i) (u i))^[k] (s₀ (u i))))
    (n := fun i => (c (u i)).len) (hc.calc hid) (fun _ => rfl) (hid.pair (h0.calc hid)) ?_
  refine (hin'.fst.pair hstep).congr fun p => ?_
  simp only [iterate_succ', comp_apply, oracleRound]

/-- One program that makes polynomially many queries and computes the functional
specification with every oracle `O`. -/
theorem PT.oracle_program {c : α → Word} {s₀ : α → σ} {q : α × σ → γ}
    {upd : α × σ × Bool → σ} {out : α × σ → β}
    (hc : PT c) (h0 : PT s₀) (hq : PT q) (hupd : PT upd) (hout : PT out)
    (hsz : ∃ B : Budget, ∀ (O : Oracle) (a : α) (k : ℕ), k ≤ (c a).len →
      size ((oracleRound q upd O a)^[k] (s₀ a)) ≤ B.atSize (size a)) :
    ∃ (M : Program) (B : Budget), ∀ (O : Oracle) (a : α) (t : ℕ) (w : Bits),
      B.atSize (size a) ≤ t → M.run t (enc a) w (some O) =
        some (enc (out (a, (oracleRound q upd O a)^[(c a).len] (s₀ a)))) := by
  obtain ⟨S, hS⟩ := hsz
  have hu : PB (fun i : Oracle × α => size i.2) (fun i => size i.2) := .self
  have h := Calc.oracleLoop (I := Oracle × α) (orc := fun i => some i.1)
    (sz := fun i => size i.2) (u := Prod.snd) (O := Prod.fst) (fun _ => rfl) hu hc h0 hq hupd
    ⟨S, fun p => hS _ _ _ p.2.le⟩
  obtain ⟨M, B, h⟩ := (hout.calc ((Calc.refl hu).pair h)).program
  exact ⟨M, B, fun O a t w ht => h (O, a) t w ht⟩

end Forest.BitLib
