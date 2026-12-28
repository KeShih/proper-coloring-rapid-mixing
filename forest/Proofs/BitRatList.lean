import Proofs.BitRat

/-!
Sums, products and powers of rationals. The bit length of every partial sum or product
is bounded by a multiple of the input length, so no size hypothesis is needed.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]

theorem size_rat (x : ℚ) : size x = 2 * x.num.natAbs.size + 2 * x.den.size + 3 := by
  have h1 : size x = (nat x.num.natAbs ++ nat x.den).length + 1 := rfl
  have h2 := size_nat x.num.natAbs
  have h3 := size_nat x.den
  simp only [size, enc_nat] at h2 h3
  rw [h1, List.length_append, h2, h3]; omega

theorem mkRat_le (z : ℤ) {d : ℕ} (hd : d ≠ 0) :
    (mkRat z d).num.natAbs ≤ z.natAbs ∧ (mkRat z d).den ≤ d := by
  rw [Rat.num_mkRat, Rat.den_mkRat, if_neg hd, if_neg hd]
  exact ⟨Int.natAbs_ediv_le_natAbs _ _, Nat.div_le_self _ _⟩

theorem size_rat_mul (x y : ℚ) : size (x * y) ≤ size x + size y := by
  have h := mkRat_le (x.num * y.num) (Nat.mul_ne_zero x.den_nz y.den_nz)
  rw [← Rat.mul_def', Int.natAbs_mul] at h
  have h1 := (Nat.size_le_size h.1).trans (natSize_mul _ _)
  have h2 := (Nat.size_le_size h.2).trans (natSize_mul _ _)
  rw [size_rat, size_rat, size_rat]
  omega

/-- Numerators and denominators of a sum are bounded by the total length of its terms. -/
theorem rat_sum_bound (l : List ℚ) :
    l.sum.den ≤ 2 ^ (body l).len ∧ l.sum.num.natAbs ≤ 2 ^ (2 * (body l).len) := by
  induction l with
  | nil => simp [body_nil]
  | cons x l ih =>
    have h := mkRat_le (x.num * l.sum.den + l.sum.num * x.den)
      (Nat.mul_ne_zero x.den_nz l.sum.den_nz)
    rw [← Rat.add_def', ← List.sum_cons] at h
    rw [len_body_cons, size_rat]
    generalize (body l).len = E at *
    generalize l.sum = s at *
    have hn := Nat.lt_size_self x.num.natAbs
    have hd := Nat.lt_size_self x.den
    generalize x.num.natAbs.size = a at *
    generalize x.den.size = b at *
    refine ⟨h.2.trans ?_, h.1.trans ?_⟩
    · calc x.den * s.den ≤ 2 ^ b * 2 ^ E := Nat.mul_le_mul hd.le ih.1
        _ = 2 ^ (b + E) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (x.num * s.den + s.num * x.den).natAbs
          ≤ x.num.natAbs * s.den + s.num.natAbs * x.den := by
            refine (Int.natAbs_add_le _ _).trans ?_
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        _ ≤ 2 ^ a * 2 ^ E + 2 ^ (2 * E) * 2 ^ b :=
            Nat.add_le_add (Nat.mul_le_mul hn.le ih.1) (Nat.mul_le_mul ih.2 hd.le)
        _ ≤ 2 ^ (a + b + 2 * E) + 2 ^ (a + b + 2 * E) := by
            rw [← pow_add, ← pow_add]
            exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
        _ = 2 ^ (a + b + 2 * E + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem natSize_le_of_le_pow {n k : ℕ} (h : n ≤ 2 ^ k) : n.size ≤ k + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.pow_pos (n := k) (show 0 < 2 by omega)
  omega

theorem size_rat_sum (l : List ℚ) : size l.sum ≤ 6 * size l + 7 := by
  obtain ⟨h1, h2⟩ := rat_sum_bound l
  have h3 := natSize_le_of_le_pow h1
  have h4 := natSize_le_of_le_pow h2
  have h5 := size_list l
  rw [size_rat]; omega

namespace PT
variable {u v : α → ℚ} {l : α → List ℚ}

@[fun_prop] theorem ratSum (h : PT l) : PT (fun a => (l a).sum) := by
  have h1 : PT (fun a => (l a).foldl (fun s b => s + b) 0) := by
    refine foldl (f := fun _ s b => s + b) h (const 0) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := ((PB.const 6).mul h.size_le).add (.const 7)
    refine ⟨B, fun a l' hl => ?_⟩
    rw [← List.sum_eq_foldl]
    have h1 := size_rat_sum l'
    have h2 := size_sublist hl.sublist
    have h3 := hB a
    beta_reduce at h3
    omega
  exact h1.congr fun a => List.sum_eq_foldl.symm

@[fun_prop] theorem ratProd (h : PT l) : PT (fun a => (l a).prod) := by
  have h1 : PT (fun a => (l a).foldl (fun s b => s * b) 1) := by
    refine foldl_growth (f := fun _ s b => s * b) h (const 1) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := h.size_le
    refine ⟨B, fun a s b hb => ?_⟩
    have h1 := size_rat_mul s b
    have h2 := size_elem_le hb
    have h3 := hB a
    beta_reduce at h3
    omega
  exact h1.congr fun a => List.prod_eq_foldl.symm

/-- Powers of rationals with a unary exponent. -/
@[fun_prop] theorem rat_pow_len {w : α → Word} (hu : PT u) (hw : PT w) :
    PT (fun a => u a ^ (w a).len) := by
  have h : PT (fun a => (fun s => s * u a)^[(w a).len] 1) := by
    refine iterate_growth (f := fun a s => s * u a) hw (const 1) (by fun_prop) ?_
    obtain ⟨B, hB⟩ := hu.size_le
    exact ⟨B, fun a s => (size_rat_mul s (u a)).trans (Nat.add_le_add_left (hB a) _)⟩
  refine h.congr fun a => ?_
  rw [mul_right_iterate]; simp

@[fun_prop] theorem rat_min (hu : PT u) (hv : PT v) : PT (fun a => Min.min (u a) (v a)) :=
  ((hu.rat_dec_le hv).cond hu hv).congr fun a => by
    rw [min_def]; by_cases h : u a ≤ v a <;> simp [h]

@[fun_prop] theorem rat_max (hu : PT u) (hv : PT v) : PT (fun a => Max.max (u a) (v a)) :=
  ((hu.rat_dec_le hv).cond hv hu).congr fun a => by
    rw [max_def]; by_cases h : u a ≤ v a <;> simp [h]

/-- A sum over list entries. -/
theorem ratSum_map {f : α → β → ℚ} {xs : α → List β} (h : PT xs)
    (hf : PT (fun p : α × β => f p.1 p.2)) : PT (fun a => ((xs a).map (f a)).sum) :=
  (map h hf).ratSum

theorem ratProd_map {f : α → β → ℚ} {xs : α → List β} (h : PT xs)
    (hf : PT (fun p : α × β => f p.1 p.2)) : PT (fun a => ((xs a).map (f a)).prod) :=
  (map h hf).ratProd

end PT
end Forest.BitLib
