import Targets.Machine

/-!
Polynomial bounds. `PB sz g` says that `g i` is at most one fixed `Budget`
evaluated at the size `sz i`, uniformly over the index type.
-/

set_option autoImplicit false
namespace Forest.BitLib
open Bit

theorem Budget.atSize_mono (B : Budget) {s t : ℕ} (h : s ≤ t) : B.atSize s ≤ B.atSize t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem Budget.atSize_pos (B : Budget) (s : ℕ) : 0 < B.atSize s :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

theorem Budget.exists_add (A B : Budget) :
    ∃ C : Budget, ∀ s, A.atSize s + B.atSize s ≤ C.atSize s := by
  refine ⟨⟨A.coeff + B.coeff + 1, max A.power B.power⟩, fun s => ?_⟩
  have h1 := Nat.pow_le_pow_right (show 0 < s + 2 by omega) (le_max_left A.power B.power)
  have h2 := Nat.pow_le_pow_right (show 0 < s + 2 by omega) (le_max_right A.power B.power)
  have h3 := Nat.mul_le_mul_left (A.coeff + 1) h1
  have h4 := Nat.mul_le_mul_left (B.coeff + 1) h2
  simp only [Budget.atSize]
  linarith [h3, h4]

theorem Budget.exists_mul (A B : Budget) :
    ∃ C : Budget, ∀ s, A.atSize s * B.atSize s ≤ C.atSize s := by
  refine ⟨⟨(A.coeff + 1) * (B.coeff + 1), A.power + B.power⟩, fun s => ?_⟩
  simp only [Budget.atSize, pow_add]
  nlinarith [Nat.zero_le ((s + 2) ^ A.power * (s + 2) ^ B.power)]

theorem Budget.exists_comp (A B : Budget) :
    ∃ C : Budget, ∀ s, A.atSize (B.atSize s) ≤ C.atSize s := by
  refine ⟨⟨(A.coeff + 1) * (B.coeff + 3) ^ A.power, B.power * A.power⟩, fun s => ?_⟩
  simp only [Budget.atSize]
  have h1 : 1 ≤ (s + 2) ^ B.power := Nat.one_le_pow _ _ (by omega)
  have h2 : (B.coeff + 1) * (s + 2) ^ B.power + 2 ≤ (B.coeff + 3) * (s + 2) ^ B.power := by
    nlinarith
  have h3 := Nat.pow_le_pow_left h2 A.power
  rw [mul_pow, ← pow_mul] at h3
  calc _ ≤ (A.coeff + 1) * ((B.coeff + 3) ^ A.power * (s + 2) ^ (B.power * A.power)) :=
        Nat.mul_le_mul_left _ h3
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

variable {I J : Type*}

def PB (sz g : I → ℕ) : Prop := ∃ B : Budget, ∀ i, g i ≤ B.atSize (sz i)

namespace PB
variable {sz sz' g h : I → ℕ}

theorem mono (hh : PB sz h) (hg : ∀ i, g i ≤ h i) : PB sz g := by
  obtain ⟨B, hB⟩ := hh
  exact ⟨B, fun i => (hg i).trans (hB i)⟩

theorem const (k : ℕ) : PB sz (fun _ => k) :=
  ⟨⟨k, 0⟩, fun i => by simp [Budget.atSize]⟩

theorem self : PB sz sz := ⟨⟨0, 1⟩, fun i => by simp [Budget.atSize]⟩

theorem budget (B : Budget) : PB sz (fun i => B.atSize (sz i)) := ⟨B, fun _ => le_rfl⟩

theorem add (hg : PB sz g) (hh : PB sz h) : PB sz (fun i => g i + h i) := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨B, hB⟩ := hh
  obtain ⟨C, hC⟩ := Budget.exists_add A B
  exact ⟨C, fun i => (Nat.add_le_add (hA i) (hB i)).trans (hC _)⟩

theorem mul (hg : PB sz g) (hh : PB sz h) : PB sz (fun i => g i * h i) := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨B, hB⟩ := hh
  obtain ⟨C, hC⟩ := Budget.exists_mul A B
  exact ⟨C, fun i => (Nat.mul_le_mul (hA i) (hB i)).trans (hC _)⟩

theorem pow (hg : PB sz g) (k : ℕ) : PB sz (fun i => g i ^ k) := by
  induction k with
  | zero => simpa using const (sz := sz) 1
  | succ k ih => simpa [pow_succ] using ih.mul hg

theorem max (hg : PB sz g) (hh : PB sz h) : PB sz (fun i => Max.max (g i) (h i)) :=
  (hg.add hh).mono fun i => by omega

/-- Change of the size measure. -/
theorem trans (hg : PB sz' g) (hs : PB sz sz') : PB sz g := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨B, hB⟩ := hs
  obtain ⟨C, hC⟩ := Budget.exists_comp A B
  exact ⟨C, fun i => (hA i).trans ((Budget.atSize_mono A (hB i)).trans (hC _))⟩

theorem comap (hg : PB sz g) (φ : J → I) : PB (fun j => sz (φ j)) (fun j => g (φ j)) := by
  obtain ⟨B, hB⟩ := hg
  exact ⟨B, fun j => hB _⟩

/-- A budget in a polynomially bounded size. -/
theorem atSize (B : Budget) (hg : PB sz g) : PB sz (fun i => B.atSize (g i)) :=
  (budget (sz := g) B).trans hg

theorem of_le (h : ∀ i, g i ≤ sz i) : PB sz g := self.mono h

end PB

end Forest.BitLib
