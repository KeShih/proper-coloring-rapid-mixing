import Thermal.Explicit
import Optimal
/-! Zero-temperature specialization to the uniform proper-coloring heat bath. -/
open Finset Potts ColoringFiveQuarters
open Optimal (phi)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {x y : V → ℕ}

lemma states_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    states G q 0 = Ω G (unifList q) := if_pos rfl

lemma weight_zero (hx : x ∈ Ω G (unifList q)) :
    weight G 0 x = 1 := by
  have he : mono G x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨ha,h⟩ := Counting.mem_mono_mk.mp he
      exact (mem_filter.mp hx).2 i j ha h
  simp [weight,he]

lemma partition_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    ∑ y ∈ Ω G (unifList q), weight G 0 y = ((Ω G (unifList q)).card : ℝ) := by
  rw [sum_congr rfl (fun _ hy => weight_zero hy),sum_const,nsmul_eq_mul,mul_one]

lemma expect_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (f : (V → ℕ) → ℝ) :
    expect G q 0 f = finE (Ω G (unifList q)) f := by
  rw [expect,states_zero,partition_zero,finE]
  congr 1
  exact sum_congr rfl fun y hy => by rw [weight_zero hy,one_mul]

lemma zero_score (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (x : V → ℕ) (a : ℕ) :
    score 0 (G.neighborFinset i) x a = if ∀ j, G.Adj i j → x j ≠ a then (1:ℝ) else 0 := by
  rw [score_pow]
  split
  · rename_i h
    have he : (G.neighborFinset i).filter (fun j => a = x j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h j ((G.mem_neighborFinset i j).mp (mem_filter.mp hj).1) (mem_filter.mp hj).2.symm
    simp [he]
  · rename_i h
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    exact zero_pow (card_pos.mpr ⟨j,mem_filter.mpr ⟨(G.mem_neighborFinset i j).mpr hj,h.symm⟩⟩).ne'

lemma resample_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (i : V)
    (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    resample G q 0 i f x = Pv G (unifList q) i f x := by
  simp only [resample,norm,zero_score,ite_mul,one_mul,zero_mul,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma heat_zero (hx : x ∈ Ω G (unifList q)) (hy : y ∈ Ω G (unifList q)) :
    heat G q 0 x y = heatBathKernel G (unifList q) x y := by
  have h := markovApply_heatBathKernel (fun z => if z = y then 1 else 0) hx
  simp only [markovApply,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hy,PheatBath] at h
  simp only [heat,resample_zero]
  exact h.symm

lemma power_zero (hx : x ∈ Ω G (unifList q)) (hy : y ∈ Ω G (unifList q)) (t : ℕ) :
    markovPow (Ω G (unifList q)) (heat G q 0) t x y =
      markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t x y := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [markovPow,markovPow]
    exact sum_congr rfl fun z hz => by rw [heat_zero hx hz,ih hz]

lemma distance_zero (hx : x ∈ Ω G (unifList q)) (t : ℕ) :
    distance G q 0 t x = tvDist (Ω G (unifList q))
      (markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t x) := by
  rw [distance,states_zero,tvDist]
  congr 1
  exact sum_congr rfl fun y hy => by
    rw [power_zero hx hy,gibbs,states_zero,weight_zero hy,partition_zero]

lemma entropy_zero {C D : ℝ} (hC : 1 ≤ C) (hle : C ≤ D) (h : Optimal.AT G q C) :
    EntropyBound G q 0 D := by
  intro f hf
  rw [states_zero] at hf
  simp only [expect_zero,resample_zero]
  apply (h f hf).trans
  apply mul_le_mul_of_nonneg_right hle
  have hc := zero_lt_one.trans_le hC
  exact nonneg_of_mul_nonneg_right ((Optimal.ent_nonneg hf).trans (h f hf)) hc

end Thermal
