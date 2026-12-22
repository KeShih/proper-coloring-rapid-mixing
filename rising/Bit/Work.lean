import Bit.Width
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A scalar-register cost model.

A job has an extensional output and the work of evaluating it. Composition
passes a materialized intermediate result. A table is computed once, row by
row, before it can be read. We account for all rows even when a Boolean
reduction could stop early. Indices range only over explicitly stored arrays.
The fixed charges for scalar operations are specified at application sites.
-/
namespace Bit.Work
open Finset
universe u v
structure Job (α : Type u) where
  out : α
  ticks : ℕ

variable {α : Type u} {β : Type v}
def step (a : α) (n : ℕ) : Job α := ⟨a,n⟩

def Job.next (x : Job α) (f : α → Job β) : Job β :=
  let y := f x.out
  ⟨y.out,x.ticks + y.ticks⟩

def Job.write (x : Job α) (f : α → β) : Job β := ⟨f x.out,x.ticks+1⟩

def Job.pad (x : Job α) (n : ℕ) : Job α := ⟨x.out,x.ticks + n⟩

def Job.charge (x : Job α) (fee : ℕ) : Job α := ⟨x.out,x.ticks*fee⟩

def table {ι : Type u} [Fintype ι] {A : ι → Type v} (f : ∀ i, Job (A i)) :
    Job (∀ i, A i) :=
  ⟨fun i => (f i).out,∑ i, ((f i).ticks+1)⟩

def select (U : Finset α) (f : α → Job Bool) : Job (Finset α) :=
  ⟨U.filter (fun i => (f i).out),∑ i ∈ U, ((f i).ticks+1)⟩

def existsIn (U : Finset α) (f : α → Job Bool) : Job Bool :=
  ⟨decide (∃ i ∈ U, (f i).out = true),∑ i ∈ U, ((f i).ticks+1)⟩

def allIn (U : Finset α) (f : α → Job Bool) : Job Bool :=
  ⟨decide (∀ i ∈ U, (f i).out = true),∑ i ∈ U, ((f i).ticks+1)⟩

def traverse (xs : List α) (f : α → Job Bool) : Job (Option α) :=
  ⟨xs.find? (fun i => (f i).out), (xs.map (fun i => (f i).ticks+1)).sum⟩

def advance (f : α → Job α) (x : α) : ℕ → Job α
  | 0 => ⟨x,0⟩
  | n+1 => (advance f x n).next f

def passes (f : α → β → Job α) (x : α) : (t : ℕ) → (Fin t → β) → Job α
  | 0, _ => ⟨x,0⟩
  | t+1, tape => (f x (tape 0)).next fun y => passes f y t (Fin.tail tape)

/-- A cubic charge for a register operation on signed integers or ratios of
width at most k. This specifies the model, independently of compiler details. -/
def fee (k : ℕ) := 32 * (2*k+4)^3

lemma fee_mono {a b : ℕ} (h : a ≤ b) : fee a ≤ fee b := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*a+4 ≤ 2*b+4) _)

@[simp] theorem out_step (a : α) (n : ℕ) : (step a n).out = a := rfl
@[simp] theorem out_next (x : Job α) (f : α → Job β) : (x.next f).out = (f x.out).out := rfl
@[simp] theorem out_write (x : Job α) (f : α → β) : (x.write f).out = f x.out := rfl
@[simp] theorem out_pad (x : Job α) (n : ℕ) : (x.pad n).out = x.out := rfl
@[simp] theorem out_charge (x : Job α) (n : ℕ) : (x.charge n).out = x.out := rfl
@[simp] theorem out_table {ι : Type u} [Fintype ι] {A : ι → Type v}
    (f : ∀ i, Job (A i)) : (table f).out = fun i => (f i).out := rfl
@[simp] theorem out_select (U : Finset α) (f : α → Job Bool) :
    (select U f).out = U.filter (fun i => (f i).out) := rfl
@[simp] theorem out_exists (U : Finset α) (f : α → Job Bool) :
    (existsIn U f).out = true ↔ ∃ i ∈ U, (f i).out = true := by simp [existsIn]
@[simp] theorem out_all (U : Finset α) (f : α → Job Bool) :
    (allIn U f).out = true ↔ ∀ i ∈ U, (f i).out = true := by simp [allIn]
@[simp] theorem out_traverse (xs : List α) (f : α → Job Bool) :
    (traverse xs f).out = xs.find? (fun i => (f i).out) := rfl

variable {a b n : ℕ}

theorem next_bound {x : Job α} {f : α → Job β} (hx : x.ticks ≤ a)
    (hy : (f x.out).ticks ≤ b) : (x.next f).ticks ≤ a+b :=
  Nat.add_le_add hx hy

theorem sum_bound {s : Finset α} {f : α → ℕ} (hs : s.card ≤ n)
    (h : ∀ i ∈ s, f i ≤ a) : ∑ i ∈ s, f i ≤ n*a := by
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

theorem table_bound {ι : Type u} [Fintype ι] {A : ι → Type v}
    {f : ∀ i, Job (A i)} (hn : Fintype.card ι ≤ n) (h : ∀ i, (f i).ticks ≤ a) :
    (table f).ticks ≤ n*(a+1) :=
  sum_bound ((card_univ : (univ : Finset ι).card = _).le.trans hn)
    (fun i _ => Nat.succ_le_succ (h i))

theorem select_bound {s : Finset α} {f : α → Job Bool}
    (hs : s.card ≤ n) (h : ∀ i ∈ s, (f i).ticks ≤ a) :
    (select s f).ticks ≤ n*(a+1) :=
  sum_bound hs (fun i hi => Nat.succ_le_succ (h i hi))

theorem all_bound {s : Finset α} {f : α → Job Bool}
    (hs : s.card ≤ n) (h : ∀ i ∈ s, (f i).ticks ≤ a) :
    (allIn s f).ticks ≤ n*(a+1) := select_bound hs h

theorem exists_bound {s : Finset α} {f : α → Job Bool}
    (hs : s.card ≤ n) (h : ∀ i ∈ s, (f i).ticks ≤ a) :
    (existsIn s f).ticks ≤ n*(a+1) := select_bound hs h

theorem traverse_bound {xs : List α} {f : α → Job Bool}
    (hs : xs.length ≤ n) (h : ∀ i, (f i).ticks ≤ a) :
    (traverse xs f).ticks ≤ n*(a+1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  clear hs
  unfold traverse
  dsimp only
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.succ_le_succ (h i))

theorem passes_bound {f : α → β → Job α} (x : α) (t : ℕ) (tape : Fin t → β)
    (h : ∀ y v, (f y v).ticks ≤ a) :
    (passes f x t tape).ticks ≤ t*a := by
  induction t generalizing x with
  | zero => simp [passes]
  | succ t ih =>
    rw [passes,Nat.succ_mul,Nat.add_comm (t*a)]
    exact next_bound (h _ _) (ih _ _)

end Bit.Work
