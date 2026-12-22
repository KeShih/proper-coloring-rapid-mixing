import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Basic
/-! A numerical, uniform notion of polynomial growth. -/
namespace Bit.Work
def Poly (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n, f n ≤ c*(n+1)^d

namespace Poly
theorem const (k : ℕ) : Poly (fun _ => k) :=
  ⟨k,0,by intro n; simp⟩

theorem var : Poly (fun n => n) :=
  ⟨1,1,by intro n; simp⟩

variable {f g : ℕ → ℕ}
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,i⟩ := hg
  refine ⟨a+c,b+d, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((i n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,i⟩ := hg
  refine ⟨a*c,b+d, fun n => ?_⟩
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (h n) (i n)

theorem pow (hf : Poly f) (k : ℕ) : Poly (fun n => (f n)^k) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^k,b*k, fun n => ?_⟩
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (h n) k

theorem compose (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,i⟩ := (const a).mul ((hg.add (const 1)).pow b)
  exact ⟨c,d, fun n => (h _).trans (i n)⟩

end Poly
end Bit.Work
