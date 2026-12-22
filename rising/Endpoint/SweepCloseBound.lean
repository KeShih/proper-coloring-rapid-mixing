import Endpoint.SweepCloseRounds
import Endpoint.ForestApplications

/-! # Precision of the joint-support comparison on a graph

The island term uses the proved block inequality. The two bad-event inputs
are individual upper bounds at each site. The threshold exponent is chosen
before the graph, and the calculation allows zero islands.
-/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.Sweep.Close

noncomputable section

universe u

variable {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q N : ℕ}

def floorMass (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (θ : W → ℝ) (s : W) : ℝ :=
  ∑ x : ↥(Ω G (unifList q)) with (availCard G (unifList q) x.val s : ℝ) < θ s,
    (f x.val)^2 / ((Ω G (unifList q)).card : ℝ)

def sweepError (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (S : Finset W) (θ : W → ℝ) : ℝ :=
  ∑ s ∈ S, (2 * Real.sqrt (2 * finNormSq (Ω G (unifList q)) (Qv G (unifList q) s f)) +
    floorMass G q f θ s)

def islandError (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (Y : Fin N → Finset W) : ℝ :=
  ∑ i, finE (Ω G (unifList q))
    (fun x => (f x - Order.project G (unifList q) (Y i) f x) ^ 2)

theorem floorMass_le (f : (W → ℕ) → ℝ) (θ : W → ℝ) (s : W)
    (bad : (W → ℕ) → Prop) [DecidablePred bad]
    (hbad : ∀ x ∈ Ω G (unifList q), (availCard G (unifList q) x s : ℝ) < θ s → bad x) :
    floorMass G q f θ s ≤ finE (Ω G (unifList q)) (Order.exception bad f) := by
  rw [floorMass,sum_filter]
  unfold finE
  conv_rhs => rw [sum_div, ← sum_attach, attach_eq_univ]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i h
    simp [Order.exception,hbad _ x.property h]
  · exact div_nonneg (Order.exception_nonneg bad f x.val) (by positivity)

theorem islandError_le (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (Y : Fin N → Finset W) (hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hy : ∀ i, DenseBlock G q (Y i)) (f : (W → ℕ) → ℝ) :
    islandError G q f Y ≤ blockC.{u} * (q : ℝ)^80 *
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  let P : BlockPartition G q := ⟨N,Y,hd,fun i => .inr (hy i)⟩
  refine le_trans (le_of_eq ?_) (block_comparison P hdeg f)
  simp only [Routing.departure,blockMean,P,islandError]
  rw [sum_coe_sort (Ω G (unifList q))
    (fun x => (1 / ((Ω G (unifList q)).card : ℝ)) *
      ∑ b, (f x - Order.project G (unifList q) (Y b) f x) ^ 2)]
  unfold finE
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [sum_div,one_div,div_eq_inv_mul]

theorem count_le (hq : 0 < q) (Y : Fin N → Finset W)
    (hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) (hy : ∀ i, DenseBlock G q (Y i)) :
    N ≤ Fintype.card W := by
  have hne (i : Fin N) : (Y i).Nonempty := card_pos.mp (by have := (hy i).1; omega)
  let e : Fin N → W := fun i => (hne i).choose
  have hi : Function.Injective e := by
    intro i j he
    by_contra hne'
    exact disjoint_left.mp (hd i j hne') (hne i).choose_spec
      (show e i ∈ Y j from he.symm ▸ (show e j ∈ Y j from (hne j).choose_spec))
  simpa using Fintype.card_le_of_injective e hi

omit [DecidableEq W] in
private theorem count_sum (S : Finset W) (g : W → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ S, g s ≤ B) : ∑ s ∈ S, g s ≤ Fintype.card W * B := by
  refine (sum_le_sum (fun s hs => h s hs)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hB

theorem sweepError_le (f : (W → ℕ) → ℝ) (S : Finset W) (θ : W → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ s ∈ S, floorMass G q f θ s ≤ B) :
    sweepError G q f S θ ≤ Fintype.card W *
      (2 * Real.sqrt (2 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) + B) := by
  refine count_sum _ _ (by positivity) fun s hs => add_le_add ?_ (h s hs)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num)
  rw [finInner_Lop_eq_sum_normSq]
  exact single_le_sum (fun i _ => finNormSq_nonneg (Ω G (unifList q)) (Qv G (unifList q) i f)) (mem_univ s)

def precisionError (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ)
    (f : (W → ℕ) → ℝ) (S low : Finset W) (θ θ' : W → ℝ)
    (Y : Fin N → Finset W) (T : ℕ) : ℝ :=
  (T + 1 : ℝ) * sweepError G q f S θ + T * (4 * Real.sqrt (islandError G q f Y)) +
    ∑ s ∈ low, floorMass G q f θ' s

theorem precision_estimate (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (Y : Fin N → Finset W) (hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hy : ∀ i, DenseBlock G q (Y i)) (f : (W → ℕ) → ℝ)
    (S low : Finset W) (θ θ' : W → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ s ∈ S, floorMass G q f θ s ≤ B)
    (hl : ∀ s ∈ low, floorMass G q f θ' s ≤ B) (T : ℕ) :
    let n := Fintype.card W
    let D := finInner (Ω G (unifList q)) f (Lop G (unifList q) f)
    precisionError G q f S low θ θ' Y T ≤
      T * (n * (2 * Real.sqrt (2 * D) + B) + 4 * Real.sqrt (blockC.{u} * (q : ℝ)^80 * D)) +
        n * (2 * Real.sqrt (2 * D) + 2 * B) := by
  unfold precisionError
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sweepError_le f S θ hB hs) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (islandError_le hdeg Y hd hy f)) (by norm_num)) (by positivity)))
    (count_sum low _ hB hl)).trans_eq ?_
  ring

/-- Choose the common error exponent before the graph and its fine islands.
The number of rounds includes the final ceiling even when there are no islands. -/
theorem precision (r : ℕ) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    ∃ J : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {F : SimpleGraph V} [DecidableRel F.Adj] {q N : ℕ},
      (∀ v, F.degree v + 2 ≤ q) → q ≤ 2 * Fintype.card V →
      ∀ (Y : Fin N → Finset V), (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) →
      (∀ i, DenseBlock F q (Y i)) →
      ∀ (f : (V → ℕ) → ℝ) (S low : Finset V) (θ θ' : V → ℝ),
        finInner (Ω F (unifList q)) f (Lop F (unifList q) f) ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ J →
        (∀ s ∈ S, floorMass F q f θ s ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ J) →
        (∀ s ∈ low, floorMass F q f θ' s ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ J) →
        let Z : ℝ := N * (1 + σ * (1 + 2 * q))
        let T := ⌈8 / β * Z * (Fintype.card V : ℝ) * Real.log (2 * (q : ℝ))⌉₊
        precisionError F q f S low θ θ' Y T ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ r := by
  obtain ⟨J,h⟩ := rounds_numerics r blockC.{u} hβ hσ
  refine ⟨J,?_⟩
  intro V _ _ _ F _ q N hdeg hq Y hd hy f S low θ θ' hD hs hl Z T
  have hqp : 0 < q := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := hdeg v
    omega
  have hdn : 0 ≤ finInner (Ω F (unifList q)) f (Lop F (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  refine (precision_estimate hdeg Y hd hy f S low θ θ' (by positivity) hs hl T).trans ?_
  unfold T
  rw [div_eq_mul_inv 8]
  exact h (Z := Z) Fintype.card_pos hqp hq (count_le hqp Y hd hy) rfl hdn (by positivity) hD le_rfl

end
end Endpoint.Sweep.Close
