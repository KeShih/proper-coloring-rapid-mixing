import Proofs.BitPT

/-!
Bounded iteration for `PT`. The step may read the outer input `a`. States must stay
polynomially small; `iterate_growth` and `wfoldl_growth` derive this from an additive
bound for one step.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

namespace PT

theorem iterate {c : α → Word} {s₀ : α → σ} {f : α → σ → σ} (hc : PT c) (h0 : PT s₀)
    (hf : PT (fun p : α × σ => f p.1 p.2))
    (hsz : ∃ B : Budget, ∀ a k, k ≤ (c a).len → size ((f a)^[k] (s₀ a)) ≤ B.atSize (size a)) :
    PT (fun a => (f a)^[(c a).len] (s₀ a)) := by
  obtain ⟨S, hS⟩ := hsz
  let I := Option Oracle × α
  let J := {p : I × ℕ // p.2 < (c p.1.2).len}
  have hid : Calc (I := I) Prod.fst (fun i => size i.2) Prod.snd Prod.snd := PT.id
  have hin : PB (fun p : J => size p.1.1.2) (fun p => size (p.1.1.2, (f p.1.1.2)^[p.1.2]
      (s₀ p.1.1.2))) := by
    refine (((PB.const 2).mul PB.self).add
      ((PB.budget S).add (.const 1))).mono fun p => ?_
    have := hS p.1.1.2 p.1.2 p.2.le
    rw [size_pair]; omega
  have hin' := Calc.refl (orc := fun p : J => p.1.1.1) hin
  have hstep := hf.calc hin'
  suffices h : Calc (I := I) Prod.fst (fun i => size i.2) Prod.snd
      (fun i => (i.2, (f i.2)^[(c i.2).len] (s₀ i.2))) from h.snd
  refine Calc.iterate (s := fun (i : I) k => (i.2, (f i.2)^[k] (s₀ i.2)))
    (n := fun i => (c i.2).len) hc (fun _ => rfl) (hid.pair h0) ?_
  refine (hin'.fst.pair hstep).congr fun p => ?_
  simp only [iterate_succ', comp_apply]

/-- Additive growth under an invariant of the reachable states. -/
theorem iterate_inv {c : α → Word} {s₀ : α → σ} {f : α → σ → σ} (P : α → σ → Prop)
    (hc : PT c) (h0 : PT s₀) (hf : PT (fun p : α × σ => f p.1 p.2)) (hP0 : ∀ a, P a (s₀ a))
    (hP : ∀ a s, P a s → P a (f a s))
    (hg : ∃ B : Budget, ∀ a s, P a s → size (f a s) ≤ size s + B.atSize (size a)) :
    PT (fun a => (f a)^[(c a).len] (s₀ a)) := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨S, hS⟩ := h0.size_le.add (hc.size_le.mul (PB.budget G))
  refine iterate hc h0 hf ⟨S, fun a k hk => le_trans ?_ (hS a)⟩
  have key : ∀ k, P a ((f a)^[k] (s₀ a)) ∧
      size ((f a)^[k] (s₀ a)) ≤ size (s₀ a) + k * G.atSize (size a) := by
    intro k
    induction k with
    | zero => simpa using hP0 a
    | succ k ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      exact ⟨hP a _ ih.1, (hG a _ ih.1).trans (by have := ih.2; omega)⟩
  exact (key k).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem iterate_growth {c : α → Word} {s₀ : α → σ} {f : α → σ → σ} (hc : PT c) (h0 : PT s₀)
    (hf : PT (fun p : α × σ => f p.1 p.2))
    (hg : ∃ B : Budget, ∀ a s, size (f a s) ≤ size s + B.atSize (size a)) :
    PT (fun a => (f a)^[(c a).len] (s₀ a)) := by
  obtain ⟨G, hG⟩ := hg
  exact iterate_inv (fun _ _ => True) hc h0 hf (fun _ => trivial) (fun _ _ _ => trivial)
    ⟨G, fun a s _ => hG a s⟩

end PT

/-- Left fold over the symbols of a raw word. -/
def Word.foldl (f : σ → Bool → σ) (s : σ) (w : Word) : σ := List.foldl f s w

omit [Code σ] in
theorem wfold_iterate (f : σ → Bool → σ) : ∀ (k : ℕ) (w : Word) (s : σ), k ≤ w.len →
    (fun p : Word × σ => (p.1.tail, f p.2 p.1.hd))^[k] (w, s) =
      (w.drop k, Word.foldl f s (List.take k w)) := by
  intro k
  induction k with
  | zero => intro w s _; rfl
  | succ k ih =>
    intro w s h
    match w, h with
    | b :: w, h =>
      have h : k ≤ Word.len w := Nat.le_of_succ_le_succ h
      exact ih w (f s b) h

namespace PT

theorem wfoldl_growth {w : α → Word} {s₀ : α → σ} {f : α → σ → Bool → σ} (hw : PT w)
    (h0 : PT s₀) (hf : PT (fun p : α × σ × Bool => f p.1 p.2.1 p.2.2))
    (hg : ∃ B : Budget, ∀ a s b, size (f a s b) ≤ size s + B.atSize (size a)) :
    PT (fun a => Word.foldl (f a) (s₀ a) (w a)) := by
  obtain ⟨G, hG⟩ := hg
  have h : PT (fun a => (fun p : Word × σ => (p.1.tail, f a p.2 p.1.hd))^[(w a).len]
      (w a, s₀ a)) := by
    refine iterate_growth (f := fun a (p : Word × σ) => (p.1.tail, f a p.2 p.1.hd)) hw
      (hw.prodMk h0) ?_ ⟨G, fun a s => ?_⟩
    · have : PT (fun p : α × Word × σ => f p.1 p.2.2 p.2.1.hd) :=
        hf.comp (g := fun p : α × Word × σ => (p.1, p.2.2, p.2.1.hd)) (by fun_prop)
      fun_prop
    · have := hG a s.2 s.1.hd
      rw [size_pair, size_prod s, size_word, size_word, Word.len_tail]
      omega
  refine h.snd.congr fun a => ?_
  rw [wfold_iterate _ _ _ _ le_rfl]
  exact congrArg (List.foldl (f a) (s₀ a)) List.take_length

end PT
end Forest.BitLib
