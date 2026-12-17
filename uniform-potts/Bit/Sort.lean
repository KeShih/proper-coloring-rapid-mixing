import Bit.Work
import Mathlib.Data.List.Sort

/-! Stable insertion sorting with a precomputed table of keys. -/
namespace Bit.Work
variable {V : Type*} (d : V → ℕ)

def ins (x : V) : List V → Job (List V)
  | [] => step [x] 1
  | y::ys =>
    if d y ≤ d x then step (x::y::ys) 4
    else (ins x ys).pad 3 |>.write (fun z => y :: z)

def arrange : List V → Job (List V)
  | [] => step [] 0
  | x::xs => (arrange xs).next (ins d x)

lemma ins_spec (x : V) (xs ys : List V) (h : ∀ y ∈ xs, ¬ d y ≤ d x)
    (hy : ∀ y ∈ ys, d y ≤ d x) : (ins d x (xs++ys)).out = xs ++ (x::ys) := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [ins,hy y (List.mem_cons_self ..)]
  | cons y xs ih =>
    have h' := h y (List.mem_cons_self ..)
    simp only [List.cons_append,ins,if_neg h',out_write,out_pad]
    exact congrArg (y :: ·) (ih fun v hv => h _ (List.mem_cons_of_mem _ hv))

lemma arrange_out (xs : List V) : (arrange d xs).out =
    xs.mergeSort (fun x y => decide (d y ≤ d x)) := by
  let le := fun (x y : V) => decide (d y ≤ d x)
  have tr (x y z) : le x y → le y z → le x z := by simp [le]; omega
  have tl (x y) : le x y || le y x := by simp [le]; omega
  induction xs with
  | nil => simp [arrange]
  | cons x xs ih =>
    obtain ⟨l,u,h1,h2,h3⟩ := List.mergeSort_cons tr tl x xs
    have hp := List.pairwise_mergeSort tr tl (x::xs)
    rw [h1] at hp
    have hy := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1
    change (ins d x (arrange d xs).out).out = List.mergeSort (x::xs) le
    rw [ih,h1,h2]
    exact ins_spec _ _ _ _ (fun i hi => by simpa [le] using h3 i hi)
      (fun i hi => by simpa [le] using hy i hi)

lemma ins_ticks (x : V) (xs : List V) : (ins d x xs).ticks ≤ 4*xs.length + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [ins,List.length_cons]
    split
    · change 4 ≤ _
      omega
    · change (ins d x ys).ticks + 3 + 1 ≤ _
      omega

lemma arrange_ticks (xs : List V) {N : ℕ} (hn : xs.length ≤ N) :
    (arrange d xs).ticks ≤ xs.length*(4*N+1) := by
  induction xs with
  | nil => simp [arrange,step]
  | cons x xs ih =>
    rw [List.length_cons] at hn
    rw [arrange,List.length_cons,Nat.succ_mul]
    refine next_bound (ih (by omega)) ?_
    apply (ins_ticks ..).trans
    rw [arrange_out,List.length_mergeSort]
    omega
end Bit.Work
