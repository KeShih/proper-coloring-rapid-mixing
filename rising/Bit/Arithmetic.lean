import Bit.Work

/-! Binary rational operations charged at operand widths. Each fold
carries its actual current accumulator, including the division-by-zero
convention of the rational field. -/
namespace Bit.Work
open Finset

theorem height_bound {x : ℚ} {K : ℕ} (h : Fits K x) : height x ≤ K :=
  Nat.clog_le_of_le_pow (max_le h.1 h.2)

def binaryOp {α : Type*} (op : ℚ → ℚ → α) (x y : ℚ) : Job α :=
  step (op x y) (fee (height x + height y + 1))

def add := binaryOp (· + ·)
def times := binaryOp (· * ·)
def divide := binaryOp (· / ·)
def diff := binaryOp (· - ·)
def leq := binaryOp (fun x y => decide (x ≤ y))
def less := binaryOp (fun x y => decide (x < y))
def eqQ := binaryOp (fun x y => decide (x = y))

lemma binaryOp_ticks {α : Type*} (op : ℚ → ℚ → α) {x y : ℚ} {A B : ℕ}
    (hx : Fits A x) (hy : Fits B y) : (binaryOp op x y).ticks ≤ fee (A+B+1) :=
  fee_mono (Nat.add_le_add_right (Nat.add_le_add (height_bound hx) (height_bound hy)) _)

def fold (op : ℚ → ℚ → ℚ) (z : ℚ) : List ℚ → Job ℚ
  | [] => step z 0
  | a :: l => (fold op z l).next (binaryOp op a)

lemma fold_out (op : ℚ → ℚ → ℚ) (z : ℚ) (xs : List ℚ) :
    (fold op z xs).out = xs.foldr op z := by
  induction xs <;> simp_all [fold,binaryOp]

def reduceCost (N K : ℕ) := N*fee (K+N*(K+1)+1)

lemma fold_bound (op : ℚ → ℚ → ℚ) (z : ℚ) (hz : Fits 0 z)
    (hop : ∀ {x y : ℚ} {a b : ℕ}, Fits a x → Fits b y → Fits (a+b+1) (op x y))
    (xs : List ℚ) {N K : ℕ} (hn : xs.length ≤ N) (ha : ∀ a ∈ xs, Fits K a) :
    Fits (xs.length*(K+1)) (fold op z xs).out ∧
    (fold op z xs).ticks ≤ xs.length * fee (K+N*(K+1)+1) := by
  induction xs with
  | nil => simpa [fold,step] using hz
  | cons a xs ih =>
    rw [List.length_cons] at hn
    have h : xs.length ≤ N := Nat.le_of_succ_le hn
    have hx := ha a (List.mem_cons_self ..)
    obtain ⟨hy,ht⟩ := ih h (fun i hi => ha _ (List.mem_cons_of_mem _ hi))
    rw [fold,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    exact ⟨(hop hx hy).mono (by omega),next_bound ht
      (binaryOp_ticks op hx (hy.mono (Nat.mul_le_mul_right _ h)))⟩

noncomputable section
variable {ι : Type*}

def product (s : Finset ι) (f : ι → ℚ) := fold (· * ·) 1 (s.toList.map f)
def total (s : Finset ι) (f : ι → ℚ) := fold (· + ·) 0 (s.toList.map f)

lemma product_out (s : Finset ι) (f : ι → ℚ) : (product s f).out = ∏ i ∈ s, f i := by
  simp [product,fold_out,← List.prod_eq_foldr]

lemma total_out (s : Finset ι) (f : ι → ℚ) : (total s f).out = ∑ i ∈ s, f i := by
  simp [total,fold_out,← List.sum_eq_foldr]

variable {N K : ℕ} {s : Finset ι} {f : ι → ℚ}

lemma product_ticks (hn : s.card ≤ N) (hf : ∀ i ∈ s, Fits K (f i)) :
    (product s f).ticks ≤ reduceCost N K := by
  have hl : (s.toList.map f).length ≤ N := by simpa
  apply (fold_bound (· * ·) 1 Fits.one (fun h g => (h.mul g).mono (Nat.le_succ _))
    _ hl (K := K) ?_).2.trans (Nat.mul_le_mul_right _ hl)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact hf _ (mem_toList.mp hi)

lemma total_ticks (hn : s.card ≤ N) (hf : ∀ i ∈ s, Fits K (f i)) :
    (total s f).ticks ≤ reduceCost N K := by
  have hl : (s.toList.map f).length ≤ N := by simpa
  apply (fold_bound (· + ·) 0 Fits.zero (fun h g => h.add g) _ hl (K := K) ?_).2.trans
    (Nat.mul_le_mul_right _ hl)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact hf _ (mem_toList.mp hi)

def power (x : ℚ) (n : ℕ) := product (range n) (fun _ => x)

lemma power_out (x : ℚ) (n : ℕ) : (power x n).out = x^n := by simp [power,product_out]
lemma power_ticks {x : ℚ} {n : ℕ} (hx : Fits K x) (hn : n ≤ N) :
    (power x n).ticks ≤ reduceCost N K :=
  product_ticks ((card_range _).le.trans hn) (fun _ _ => hx)
end
end Bit.Work
