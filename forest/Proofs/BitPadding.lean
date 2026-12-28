import Proofs.EstDom

/-! Polynomial tape padding. A program that halts on every tape of length b
also halts with the same answer when given all the coins allowed by its time
budget. Thus the tape length cannot provide any extra information. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest
open Bit

private theorem exec_append (M : Program) {fuel : ℕ} {x : M.State} {l z : Bits}
    (h : M.exec none fuel x l = some z) (r : Bits) :
    M.exec none fuel x (l ++ r) = some z := by
  induction fuel generalizing x l with
  | zero => simp [Program.exec] at h
  | succ n ih =>
    rw [Program.exec] at h ⊢
    cases e : M.table x.pc (fun i => (x.stack i).head?) with
    | halt => simpa only [e] using h
    | step m => exact ih (x := x.advance m) (by simpa only [e] using h)
    | ask f => simp [e] at h
    | coin f =>
      cases l with
      | nil => simp [e] at h
      | cons a l =>
        exact ih (x := x.advance (f a)) (l := l) (by simpa only [e] using h)

theorem estimate_pad {M : Program} {input : Bits} {z ε δ : ℚ} {fuel b k : ℕ}
    {exactZeros : Bool} (hb : b ≤ k) (h : estimate M input z ε δ fuel b exactZeros) :
    estimate M input z ε δ fuel k exactZeros := by
  obtain ⟨ht, hp⟩ := h
  let out := fun l : Bits => M.run fuel input l
  have short (l : Bits) (hl : l.length = b) :
      ∃ y : ℚ, out l = some (Bit.rat y) ∧ 0 ≤ y ∧
        (exactZeros = true → (y = 0 ↔ z = 0)) := by
    subst b
    simpa only [List.ofFn_get] using ht l.get
  have len (u : Tape k) : ((List.ofFn u).take b).length = b := by simp [hb]
  have ext (u : Tape k) : out (List.ofFn u) = out ((List.ofFn u).take b) := by
    obtain ⟨y, hy, _⟩ := short _ (len u)
    have hr : out (((List.ofFn u).take b) ++ (List.ofFn u).drop b) = some (Bit.rat y) :=
      exec_append M hy _
    rw [List.take_append_drop] at hr
    exact hr.trans hy.symm
  constructor
  · intro u
    obtain ⟨y, hy, hz⟩ := short _ (len u)
    exact ⟨y, (ext u).trans hy, hz⟩
  · let p : Bits → Prop := fun l => relative (out l) z ε
    have hprob : Est.do_lc k (fun l => p (l.take b)) = Est.do_lc b p := by
      simpa only [and_true, Nat.add_sub_of_le hb, Est.do_lc_const, if_true, mul_one]
        using Est.do_lc_append b (k-b) p (fun _ => True)
    refine le_trans hp (le_of_eq ?_)
    change Est.do_lc b p = Est.do_lc k p
    rw [← hprob]
    apply congrArg Bit.chance
    exact funext fun u => congrArg (fun a => relative a z ε) (ext u).symm

end Forest
