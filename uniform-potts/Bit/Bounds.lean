import Bit.Estimator
import Potts.Counting.FinalBound

/-! Polynomial majorants for all integer loop bounds, in the input size,
reciprocal relative accuracy, and ceiling of the binary logarithm of the inverse failure probability. -/
open Potts Final
namespace Bit

def errorBound (N E : ℕ) := 2^5 * N * E
def activityBound (N E : ℕ) := 2^22 * N^7 * E^3
def inverseBound (N E : ℕ) := 4 * N * (1 + N * activityBound N E) * errorBound N E
def sampleBound (N E : ℕ) := 4 * N * (inverseBound N E)^2
def stepBound (N E : ℕ) :=
  8 * (N+N)^2 * activityBound N E *
    (N * ((N+1)*activityBound N E) + 4*inverseBound N E)
def precisionBound (N E : ℕ) := 2 * stepBound N E * (N+2*N+1) * inverseBound N E
def pairBound (N : ℕ) := N+N
def ticketBound (N E : ℕ) :=
  N^2 * precisionBound N E + N * precisionBound N E +
    1 + pairBound N + pairBound N + precisionBound N E + N
def subBound (N : ℕ) := (N+1)*(N+1)
def batchBound (N D : ℕ) := 4 * (subBound N + D)
def unitBound (N E D : ℕ) :=
  (2 * batchBound N D + 1) * (N * sampleBound N E * (stepBound N E * ticketBound N E))
def tapeBound (N E D : ℕ) := subBound N * unitBound N E D

lemma clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le

variable {n m p N E D : ℕ} {l e d : ℚ}

structure Limits (n m p N E D : ℕ) (l e d : ℚ) : Prop where
  hn : n ≤ N
  hm : m ≤ N
  hp : p ≤ N
  hl : invUp l ≤ activityBound N E
  he : invUp e ≤ errorBound N E
  hd : rounds d ≤ batchBound N D

lemma Limits.inverse (h : Limits n m p N E D l e d) :
    accuracyInv n p l e ≤ inverseBound N E := by
  unfold accuracyInv inverseBound
  obtain ⟨_,_,_,_,_,_⟩ := h
  gcongr

lemma Limits.sample (h : Limits n m p N E D l e d) :
    trials n p l e ≤ sampleBound N E := by
  unfold trials sampleBound
  have := h.hn
  have := h.inverse
  gcongr

lemma Limits.step (h : Limits n m p N E D l e d) :
    draws n p l e ≤ stepBound N E := by
  unfold draws stepBound
  have := h.inverse
  obtain ⟨_,_,_,_,_,_⟩ := h
  gcongr

lemma Limits.prec (h : Limits n m p N E D l e d) :
    places n m p l e ≤ precisionBound N E := by
  unfold places precisionBound
  apply (clog_le _).trans
  have := h.step
  have := h.inverse
  have := h.hn
  have := h.hm
  gcongr

lemma Limits.labels (h : Limits n m p N E D l e d) :
    Sampling.labelBits p n ≤ pairBound N :=
  (clog_le _).trans (Nat.add_le_add h.hp h.hn)

lemma Limits.ticket (W : Type*) [Fintype W] [DecidableEq W]
    (h : Limits (Fintype.card W) m p N E D l e d) :
    Sampling.bitsPerStep W (Sampling.labelBits p (Fintype.card W))
      (places (Fintype.card W) m p l e) ≤ ticketBound N E := by
  have hc : Fintype.card (Sym2 W) ≤ N^2 := by
    have h' := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := W))
    rw [Fintype.card_prod] at h'
    exact h'.trans (by rw [sq]; exact Nat.mul_le_mul h.hn h.hn)
  have := h.hn
  have := h.prec
  have := h.labels
  unfold Sampling.bitsPerStep ticketBound
  gcongr

lemma Limits.tape (W : Type*) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (h : Limits (Fintype.card W) H.edgeFinset.card p N E D l e d) :
    estLen W H p l e d ≤ unitBound N E D := by
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.hd) 1)
    (Nat.mul_le_mul (Nat.mul_le_mul h.hn h.sample) (Nat.mul_le_mul h.step (h.ticket W)))

lemma denominator_bound (hd : 0 < d) : 1 / d ≤ (d.den : ℚ) := by
  rw [div_le_iff₀ hd, mul_comm]
  have h : 0 < d.num := Rat.num_pos.mpr hd
  rw [Rat.mul_den_eq_num]
  exact_mod_cast (show (1:ℤ) ≤ d.num by omega)

lemma rounds_bound {s : ℕ} (_hs : 0 < s) (_hd : 0 < d) (hk : s ≤ subBound N)
    (hD : Nat.clog 2 (invUp d) ≤ D) : rounds (d / s) ≤ batchBound N D := by
  have h : invUp (d / s) ≤ s * (invUp d) := by
    apply (Nat.ceil_le).mpr
    push_cast
    rw [div_div_eq_mul_div,one_mul]
    simpa only [invUp, ← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left ((Nat.le_ceil (1/d) : 1/d ≤ (invUp d:ℚ))) (Nat.cast_nonneg s : (0:ℚ) ≤ s)
  have h1 : s ≤ 2 ^ subBound N := hk.trans Nat.lt_two_pow_self.le
  have h2 : (invUp d) ≤ 2 ^ D := (Nat.clog_le_iff_le_pow (by norm_num : 1 < (2:ℕ))).mp hD
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul h1 h2)

end Bit
