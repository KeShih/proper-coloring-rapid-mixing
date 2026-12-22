import Thermal.Avoid

open Finset Function
open Endpoint.Pinning (liveDeg)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ x : V → ℕ} {i : V} {B R : ℝ}

private lemma normalization_ratio (hs : Scale B (spare G q B) R) (hi : i ∈ s)
    (hx : x ∈ pin q s σ) :
    (∑ a ∈ range q, boundary G B s σ i a) ≤
      norm G q B x i * Real.exp ((liveDeg G s i : ℝ)/R) := by
  let U := s.filter (G.Adj i)
  let A := ∑ a ∈ range q, boundary G B s σ i a
  let N := norm G q B x i
  have hn : spare G q B ≤ N := norm_ge hs.hB hs.h1 x i
  have hh : 0 < N := hs.hS.trans_le hn
  have hA : A - N ≤ (1-B) * liveDeg G s i := by
    unfold A N norm
    rw [← sum_sub_distrib]
    refine le_trans (b := ∑ a ∈ range q, (1 - score B U x a)) ?_ ?_
    · apply sum_le_sum
      intro a _
      rw [score_split G B a hi hx]
      change boundary G B s σ i a - boundary G B s σ i a * score B U x a ≤ _
      rw [show boundary G B s σ i a - boundary G B s σ i a * score B U x a =
          boundary G B s σ i a * (1-score B U x a) by ring]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (score_le hs.hB hs.h1 _ _ _))
        (boundary_bound G hs.hB hs.h1 _ _ _ _).2
    · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_range]
      exact sub_le_comm.mp (score_sum hs.hB hs.h1 U x q)
  have hR := hs.hR
  have hrate : 1 - B ≤ N / R := (le_div_iff₀ hR).mpr (hs.rate.trans hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hh.le)
  have hd := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) (liveDeg G s i))
  have he : N / R * liveDeg G s i = N * ((liveDeg G s i : ℝ) / R) := by ring
  rw [he] at hd
  change A ≤ N * _
  linarith

private lemma mode_lower (hs : Scale B (spare G q B) R) (hi : i ∈ s)
    (hx : x ∈ pin q s σ) (g : ℕ → ℝ) (hg : ∀ a ∈ range q, 0 ≤ g a) :
    (∑ a ∈ range q, (boundary G B s σ i a * g a) *
      score B (s.filter (G.Adj i)) x a) ≤
    (∑ a ∈ range q, boundary G B s σ i a) *
      P (law G hs.hB) q i (fun y => g (y i)) x := by
  have hn := hs.hS.trans_le (norm_ge hs.hB hs.h1 x i)
  have hu : norm G q B x i ≤ ∑ a ∈ range q, boundary G B s σ i a := by
    refine sum_le_sum fun a _ => ?_
    rw [score_split G B a hi hx]
    exact mul_le_of_le_one_right (boundary_bound G hs.hB hs.h1 _ _ _ _).1.le
      (score_le hs.hB hs.h1 _ _ _)
  rw [avg_eq G hs.hB (mem_filter.mp hx).1]
  simp only [update_self]
  have hp : 0 ≤ ∑ a ∈ range q, score B (G.neighborFinset i) x a * g a :=
    sum_nonneg fun a ha => mul_nonneg (score_pos hs.hB _ _ _).le (hg a ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (div_nonneg hp hn.le))
  rw [mul_div_cancel₀ _ hn.ne']
  exact le_of_eq (sum_congr rfl fun a _ => by rw [score_split G B a hi hx]; ring)

lemma mean_lower (hs : Scale B (spare G q B) R) (hi : i ∈ s) (hσ : σ ∈ space V q)
    (g : ℕ → ℝ) (hg : ∀ a ∈ range q, 0 ≤ g a) :
    (∑ a ∈ range q, boundary G B s σ i a * g a) ≤
      Real.exp (2 * ((liveDeg G s i : ℝ)/R)) *
        ((∑ a ∈ range q, boundary G B s σ i a) *
          E (law G hs.hB) (pin q s σ) (fun x => g (x i))) := by
  let μ := law G hs.hB
  let T := pin q s σ
  let U := s.filter (G.Adj i)
  let d := (liveDeg G s i : ℝ) / R
  let F := fun a => boundary G B s σ i a * g a
  calc
    _ ≤ Real.exp (2*d) * ∑ a ∈ range q, F a * E μ T (fun x => score B U x a) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_left_comm]
      exact le_mul_of_one_le_right
        (mul_nonneg (boundary_bound G hs.hB hs.h1 _ _ _ _).1.le (hg a ha))
        (avoid hs hσ U (filter_subset _ _) a)
    _ = Real.exp (2*d) * E μ T (fun x => ∑ a ∈ range q, F a * score B U x a) := by
      rw [weighted_mean μ T (range q) F (fun a x => score B U x a)]
    _ ≤ _ := by
      rw [← E_P μ hi σ q (fun x => g (x i))]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← E_smul]
      exact E_mono _ _ fun x hx => mode_lower hs hi hx g hg

lemma dom_pinned (hs : Scale B (spare G q B) R) (s : Finset V) (hσ : σ ∈ space V q) :
    Dom (law G hs.hB) (pin q s σ) s
      (fun i => Real.exp (3 * ((liveDeg G s i : ℝ) / R))) := by
  intro i hi g hg h hh hconst
  let μ := law G hs.hB
  let T := pin q s σ
  let d := (liveDeg G s i : ℝ) / R
  have hg' (a) (ha : a ∈ range q) : 0 ≤ g a := by
    simpa only [update_self] using hg _ (change_mem hi (own hσ _) ha)
  have hmean := mean_lower hs hi hσ g hg'
  rw [← E_P μ hi σ q (fun x => g (x i) * h x), ← E_smul]
  refine E_mono _ _ fun x hx => ?_
  rw [avg_mul G hs.hB hi hx hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hh x hx)
  rw [avg_eq G hs.hB (mem_filter.mp hx).1, div_le_iff₀ (hs.hS.trans_le (norm_ge hs.hB hs.h1 x i))]
  simp only [update_self]
  calc
    _ ≤ ∑ a ∈ range q, boundary G B s σ i a * g a := by
      refine sum_le_sum fun a ha => ?_
      rw [score_split G B a hi hx]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (boundary_bound G hs.hB hs.h1 _ _ _ _).1.le (score_le hs.hB hs.h1 _ _ _)) (hg' _ ha)
    _ ≤ _ := by
      refine hmean.trans ?_
      have he := mul_le_mul_of_nonneg_right (normalization_ratio hs hi hx) (E_nonneg μ T hg)
      refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (2*d)).le).trans_eq ?_
      change _ = Real.exp (3*d) * E μ T _ * _
      rw [show (3:ℝ)*d = 2*d + d by ring,Real.exp_add]
      ring

end Thermal
