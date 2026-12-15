import Announcement
import SpareOne.KernelProposal
import SpareOne.Mixing
import SpareOne.ConnReach
import Potts.Mixing.HeatBath
import Potts.Counting.FinalRelabel
import NoSpare.Ordinary



/-!
Independent consumer of Theorems A, B and E. The statements below use the
finite transition matrices, powers, distances and conditional entropies
explicitly. This file is external to the submitted project.
-/

open Finset
noncomputable section
namespace PaperClaims

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ)

def proper : Finset (V → ℕ) :=
  (Fintype.piFinset (fun _ : V => range q)).filter
    fun x => ∀ i j, G.Adj i j → x i ≠ x j

def choices (x : V → ℕ) (v : V) : Finset ℕ :=
  (range q).filter fun c => ∀ w, G.Adj v w → x w ≠ c

def P (x y : V → ℕ) : ℝ :=
  (∑ v : V, if y v ∈ choices G q x v ∧ Function.update x v (y v) = y
    then 1 / ((choices G q x v).card : ℝ) else 0) / Fintype.card V

def M (x y : V → ℕ) : ℝ :=
  (∑ v : V, (((range q).filter fun c =>
    (if Function.update x v c ∈ proper G q then Function.update x v c else x) = y).card : ℝ)
    / q) / Fintype.card V

def step (K : (V → ℕ) → (V → ℕ) → ℝ) : ℕ → (V → ℕ) → (V → ℕ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ proper G q, K x z * step K t z y

def succeeds (K : (V → ℕ) → (V → ℕ) → ℝ) (δ : ℝ) (t : ℕ) : Prop :=
  ∀ x : V → ℕ, (∀ v, x v < q) → (∀ v w, G.Adj v w → x v ≠ x w) →
    (1 / 2 : ℝ) * ∑ y ∈ proper G q, |step G q K t x y - 1 / ((proper G q).card : ℝ)| ≤ δ

def mixesBy (K : (V → ℕ) → (V → ℕ) → ℝ) (δ T : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) ≤ T ∧ succeeds G q K δ t

private lemma step_agrees (K : (V → ℕ) → (V → ℕ) → ℝ) (t : ℕ) (x y : V → ℕ) :
    step G q K t x y = ColoringFiveQuarters.markovPow (proper G q) K t x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih => simp only [step, ColoringFiveQuarters.markovPow, ih]

private lemma from_max [Nonempty V] (hq : G.maxDegree + 2 ≤ q) {δ T : ℝ}
    (hh : ∃ t, Endpoint.worstDistance G q hq t ≤ δ)
    (hm : ∃ t, Potts.Jerrum.jerrumWorstDistance G q hq t ≤ δ)
    (bounds : (Endpoint.mixingTime G q hq δ hh : ℝ) ≤ T ∧
       (Potts.Jerrum.jerrumMixingTime G q hq δ hm : ℝ) ≤ T) :
    mixesBy G q (P G q) δ T ∧ mixesBy G q (M G q) δ T := by
  have hP := Nat.find_spec hh
  have hM := Nat.find_spec hm
  rw [Endpoint.worstDistance_le_iff] at hP
  rw [Potts.Jerrum.jerrumWorstDistance, Finset.sup'_le_iff] at hM
  refine ⟨⟨Nat.find hh, bounds.1, ?_⟩, ⟨Nat.find hm, bounds.2, ?_⟩⟩
  · intro x hx hg
    have hx' : x ∈ proper G q :=
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun v => mem_range.mpr (hx v)), hg⟩
    simp only [step_agrees]
    exact hP x hx'
  · intro x hx hg
    have hx' : x ∈ proper G q :=
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun v => mem_range.mpr (hx v)), hg⟩
    simp only [step_agrees]
    exact hM x hx'

theorem A :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℕ, 0 < c ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), H.maxDegree + 2 ≤ k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      mixesBy H k (P H k) δ (a * (Fintype.card W : ℝ)^c * Real.log (1/δ)) ∧
      mixesBy H k (M H k) δ (a * (Fintype.card W : ℝ)^c * Real.log (1/δ)) := by
  obtain ⟨a, ha, c, hc, h⟩ := Optimal.polynomial_mixing_time
  refine ⟨a, ha, c, by omega, ?_⟩
  intro W _ _ _ H _ k hk δ hδ hu
  obtain ⟨hh, hm, hb⟩ := h W H k hk δ hδ hu
  exact from_max H k hk hh hm hb

theorem B (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), H.maxDegree + 2 ≤ k →
      (1 + ε) * H.maxDegree ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      mixesBy H k (P H k) δ (c * Fintype.card W * Real.log (Fintype.card W / δ)) ∧
      mixesBy H k (M H k) δ (c * Fintype.card W * Real.log (Fintype.card W / δ)) := by
  obtain ⟨c, hc, h⟩ := Optimal.optimal_mixing_time ε hε
  refine ⟨c, hc, ?_⟩
  intro W _ _ _ H _ k hk he δ hδ hu
  obtain ⟨hh, hm, hb⟩ := h W H k hk he δ hδ hu
  exact from_max H k hk hh hm hb

def avg (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :=
  (∑ x ∈ T, f x) / T.card

def phi (x : ℝ) := x * Real.log x

def entropy (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :=
  avg T (fun x => phi (f x)) - phi (avg T f)

def resampleMean (v : V) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  (∑ c ∈ choices G q x v, f (Function.update x v c)) / (choices G q x v).card

def conditionalEntropy (v : V) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  resampleMean G q v (fun y => phi (f y)) x - phi (resampleMean G q v f x)

open ColoringFiveQuarters in
private lemma site_eq (v : V) (f : (V → ℕ) → ℝ) :
    avg (proper G q) (conditionalEntropy G q v f) =
      Optimal.site G q (proper G q) v f := by
  change finE (Ω G (unifList q)) (fun x =>
      Pv G (unifList q) v (fun y => phi (f y)) x -
      phi (Pv G (unifList q) v f x)) =
    finE (Ω G (unifList q)) (fun x => phi (f x) - phi (Pv G (unifList q) v f x))
  rw [finE_sub, finE_Pv_eq, finE_sub]

theorem E (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), H.maxDegree + 2 ≤ k →
      (1 + ε) * H.maxDegree ≤ k →
      ∀ f : (W → ℕ) → ℝ, (∀ x ∈ proper H k, 0 ≤ f x) →
      entropy (proper H k) f ≤ B * ∑ v : W, avg (proper H k) (conditionalEntropy H k v f) := by
  obtain ⟨B, hB, h⟩ := Optimal.uniform_tensorization ε hε
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro W _ _ _ H _ k hk he f hf
  simp only [site_eq]
  exact h W H k hk he f hf

#print axioms PaperClaims.A
#print axioms PaperClaims.B
#print axioms PaperClaims.E
end PaperClaims


end


/-! An independent statement of D. The proposal graph below has precisely
one edge for each legal exchange supported on a tree. The proposal identity
separately verifies that the rank implementation has these rates. -/

open Finset
open scoped Classical
noncomputable section
namespace TreeClaims

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → Finset ℕ) (q : ℕ)

def states : Finset (V → ℕ) :=
  (Fintype.piFinset L).filter fun x => ∀ v w, G.Adj v w → x v ≠ x w

def changeSet (x y : V → ℕ) : Finset V :=
  univ.filter fun i => x i ≠ y i

def exchange (x y : V → ℕ) : Prop :=
  (G.induce (↑(changeSet x y) : Set V)).IsTree ∧
  ∀ i ∈ changeSet x y, ∀ j ∈ changeSet x y,
    (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i)

def K (x y : V → ℕ) : ℝ :=
  let n := (Fintype.card V : ℝ)
  let neighbors := (states G L).filter (exchange G x)
  (1 / 2 : ℝ) * ((if x = y then 1 else 0) +
    ((if exchange G x y then 1 / (n * q) else 0) +
    (if x = y then 1 - neighbors.card / (n * q) else 0)))

def step : ℕ → (V → ℕ) → (V → ℕ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ states G L, K G L q x z * step t z y

def mean (f : (V → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ states G L, f x) / (states G L).card

def gap (γ : ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ,
    γ * mean G L (fun x => (f x - mean G L f) * (f x - mean G L f)) ≤
      mean G L (fun x => f x * (f x - ∑ y ∈ states G L, K G L q x y * f y))

private lemma agrees (t : ℕ) (x y : V → ℕ) :
    step G L q t x y = ColoringFiveQuarters.markovPow (states G L) (K G L q) t x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih => simp only [step, ColoringFiveQuarters.markovPow, ih]

variable [Nonempty V]

theorem D (hl : ∀ v, G.degree v + 1 ≤ (L v).card) (hp : ∀ v, L v ⊆ range q) :
    (∀ x ∈ states G L, ∀ y ∈ states G L,
      Relation.ReflTransGen (fun u w => u ∈ states G L ∧ w ∈ states G L ∧
        0 < K G L q u w) x y) ∧
    (∀ x ∈ states G L, ∀ y ∈ states G L, 0 ≤ K G L q x y) ∧
    (∀ x ∈ states G L, ∑ y ∈ states G L, K G L q x y = 1) ∧
    (∀ x ∈ states G L, ∀ y ∈ states G L, K G L q x y = K G L q y x) ∧
    gap G L q (1 / (2 * (Fintype.card V : ℝ) * q)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ x ∈ states G L, ∀ t : ℕ, 2 * (Fintype.card V : ℝ) * q *
      ((Fintype.card V : ℝ) * Real.log q + Real.log (1 / δ)) ≤ t →
      (1 / 2 : ℝ) * ∑ y ∈ states G L,
        |step G L q t x y - 1 / ((states G L).card : ℝ)| ≤ δ) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hq : 0 < q := by
    have ha := (hl v).trans (Finset.card_le_card (hp v))
    rw [card_range] at ha
    omega
  have hn := Fintype.card_pos (α := V)
  have rev := SpareOne.kernel_isRevPSD G L q hp hq
  refine ⟨?_, rev.nonneg, rev.row_sum, rev.symm, SpareOne.sampler_gap G L q hl hp hq, ?_⟩
  · intro x hx y hy
    have conn := SpareOne.reachable_on_colorings (G := G) (L := L) hl hx hy
    clear hx hy
    induction conn with
    | refl => exact .refl
    | tail _ h ih =>
      refine ih.tail ⟨h.1, h.2.1, ?_⟩
      rw [show K G L q = SpareOne.kernel G L q from rfl,
          SpareOne.kernel_of_treeFlip G L q h.2.2]
      positivity
  · intro δ hδ x hx t ht
    simp only [agrees]
    exact SpareOne.sampler_mixing G L q hl hp hq hδ hx ht

#print axioms TreeClaims.D
end TreeClaims

end


/-! The real-parameter heat bath for Theorem F(ii). Parameter b may be
replaced by min b 1 in the upper bound, including for graphs without edges. -/

open Finset
noncomputable section
namespace PottsClaims

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → Finset ℕ) (B : Sym2 V → ℝ)

def weight (x : V → ℕ) : ℝ :=
  (if x ∈ Fintype.piFinset L then 1 else 0) *
  ∏ e ∈ G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => decide (x u = x v), fun _ _ => by simp [eq_comm]⟩ e = true), B e

def heat (x y : V → ℕ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ c ∈ L v,
    if y = Function.update x v c then
      weight G L B (Function.update x v c) /
        ∑ d ∈ L v, weight G L B (Function.update x v d)
    else 0

def steps : ℕ → (V → ℕ) → (V → ℕ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ Fintype.piFinset L, heat G L B x z * steps t z y

def degreeExp (q : ℕ) (b : ℝ) := 4 * ((q : ℝ) - 1) / b

def timeBound (n m q : ℕ) (b δ : ℝ) : ℝ :=
  let k := degreeExp q b
  n * (Real.exp k * ((m : ℝ) + 1) ^ k) *
    ((m * Real.log (1 / b) + n * Real.log q) / 2 + Real.log (1 / δ))

private lemma agrees (t : ℕ) (x y : V → ℕ) :
    steps G L B t x y = Potts.Loc.heatPow L (Potts.pw G B L) t x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih => simp only [steps, Potts.Loc.heatPow, ih]; rfl

theorem F_mix [Nonempty V] (q : ℕ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ v, L v ⊆ range q) (hne : ∀ v, (L v).Nonempty)
    (hf : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (he : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1)
    (x : V → ℕ) (hx : x ∈ Fintype.piFinset L)
    (t : ℕ) (ht : timeBound (Fintype.card V) G.edgeFinset.card q (min b 1) δ ≤ t) :
    (1 / 2 : ℝ) * ∑ y ∈ Fintype.piFinset L,
      |steps G L B t x y - weight G L B y / (∑ z ∈ Fintype.piFinset L, weight G L B z)| ≤ δ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨c, hc⟩ := hne v
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Nat.zero_le c |>.trans_lt (mem_range.mp (hl v hc)))
  have hp : 0 < min b 1 := lt_min hb zero_lt_one
  have hmin : min b 1 ≤ 1 := min_le_right _ _
  have hf' : ∀ e ∈ G.edgeFinset, min b 1 ≤ B e ∧ B e ≤ 1 :=
    fun e h => ⟨(min_le_left b 1).trans (hf e h).1, (hf e h).2⟩
  have hg := Potts.Loc.critD_le hq hp hmin G.edgeFinset.card
  have h1 := Real.log_nonneg ((one_le_div hp).mpr hmin)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have h3 := Real.log_nonneg ((one_le_div hδ).mpr hu)
  have ht' : Potts.Loc.mixTime (Fintype.card V) G.edgeFinset.card q (min b 1) δ
      (Potts.Loc.critD q (min b 1) G.edgeFinset.card) ≤ t := by
    apply Nat.ceil_le.mpr
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (Fintype.card V)))
      (by positivity : 0 ≤ ((G.edgeFinset.card : ℝ) * Real.log (1 / min b 1) +
        Fintype.card V * Real.log q) / 2 + Real.log (1 / δ))) ht
  simp only [agrees]
  exact Potts.list_potts_mixing G hl hne hp hf' he hδ hx ht'

#print axioms PottsClaims.F_mix
end PottsClaims

end


/-! A second route to the probabilistic assertions of Theorem C. The small
palette branch specializes the explicit-list algorithm of F(i) to factors zero.
The large palette branch uses no random bits and need not construct the lists.
No model of bit-operation costs is claimed here. -/

open Finset
open scoped Classical
noncomputable section
namespace CountClaims

structure Procedure where
  bits : ℕ
  run : (Fin bits → Bool) → ℝ

def succeeds (proc : Procedure) (Z ε δ bound : ℝ) : Prop :=
  (Z = 0 → ∀ w, proc.run w = 0) ∧
  (0 < Z → ∀ w, 0 < proc.run w) ∧
  1 - δ ≤ (((univ.filter fun w => |proc.run w - Z| ≤ ε * Z).card : ℝ) / 2 ^ proc.bits) ∧
  (proc.bits : ℝ) ≤ bound

def budget (N ε δ : ℝ) : ℝ :=
  2 ^ 256 * N ^ 80 * (1 / ε) ^ 32 * (Real.log (1 / δ) + 1)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (L : V → Finset ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def mono (x : V → ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (x u = x v), fun _ _ => by simp [eq_comm]⟩ e = true

def partition : ℝ :=
  ∑ x ∈ Fintype.piFinset L, ∏ e ∈ mono G x, (β e : ℝ)

def pottsProc : Procedure :=
  ⟨Potts.Final.finalLenNames G L β ε δ, Potts.Final.finalAlgNames G L β ε δ⟩

theorem F_count (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (he : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ ((L v).card : ℚ))
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    succeeds (pottsProc G L β ε δ) (partition G L β) ε δ
      (budget ((Fintype.card V : ℝ) + G.edgeFinset.card + (univ.biUnion L).card + 2) ε δ) :=
  (Potts.Final.list_potts_fpras_names G L β hβ he ε δ hε hε1 hδ hδ1
    (partition G L β) rfl).2

variable (q : ℕ)

def count : ℝ :=
  (((Fintype.piFinset (fun _ : V => range q)).filter
    fun x => ∀ i j, G.Adj i j → x i ≠ x j).card : ℝ)

private theorem card_eq :
    partition G (fun _ => range q) (fun _ => 0) = count G q := by
  unfold partition count
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : ∀ i j, G.Adj i j → x i ≠ x j
  · have hempty : mono G x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hp := Potts.Counting.mem_mono_mk.mp (show s(u,v) ∈ Potts.mono G x from he)
        exact h u v hp.1 hp.2
    rw [if_pos h, hempty, Finset.prod_empty]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,j,hij,he⟩ := h
    apply Finset.prod_eq_zero (i := s(i,j))
    · exact Potts.Counting.mem_mono_mk.mpr ⟨hij, he⟩
    · simp

def colorProc : Procedure :=
  if 2 * (G.edgeFinset.card : ℚ) < ε * q then
    ⟨0, fun _ => (q : ℝ) ^ Fintype.card V⟩
  else pottsProc G (fun _ => range q) (fun _ => 0) ε δ

/-- Relative error, exact zeros, positivity on every tape and a bit bound
independent of the numerical value of the binary input q. -/
theorem C (hΔ : G.maxDegree ≤ q)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    succeeds (colorProc G ε δ q) (count G q) ε δ
      (budget ((Fintype.card V : ℝ) + G.edgeFinset.card +
         2 * G.edgeFinset.card / (ε : ℝ) + 2) ε δ) := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  have he' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hd' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hl := Real.log_nonneg ((one_le_div hd).mpr hd'.le)
  unfold colorProc
  split
  · rename_i h
    have hq : 2 * (G.edgeFinset.card : ℝ) < (ε : ℝ) * q := by exact_mod_cast h
    have ha : |(q : ℝ) ^ Fintype.card V - count G q| ≤ (ε : ℝ) * count G q :=
      NoSpare.Ordinary.large_palette (G := G) he he' hq
    have hpos : (0 : ℝ) < q := pos_of_mul_pos_right
      (lt_of_le_of_lt (by positivity) hq) he.le
    have hp : 0 < (q : ℝ) ^ Fintype.card V := by positivity
    refine ⟨?_, fun _ _ => hp, ?_, ?_⟩
    · intro h0 _
      rw [h0, sub_zero, abs_of_pos hp, mul_zero] at ha
      exact (hp.not_ge ha).elim
    · change 1 - (δ : ℝ) ≤ (((univ.filter fun _ : Fin 0 → Bool =>
        |(q : ℝ) ^ Fintype.card V - count G q| ≤ (ε : ℝ) * count G q).card : ℝ) / 2 ^ (0 : ℕ))
      simpa [ha] using hd.le
    · change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      unfold budget
      positivity
  · rename_i h
    have hsmall : (ε : ℝ) * q ≤ 2 * G.edgeFinset.card := by exact_mod_cast le_of_not_gt h
    have hL : ∀ v, ∑ _e ∈ G.incidenceFinset v, (1 - (0 : ℚ)) ≤ ((range q).card : ℚ) := by
      intro v
      simpa only [sub_zero, sum_const, nsmul_eq_mul, mul_one,
        SimpleGraph.card_incidenceFinset_eq_degree, card_range, Nat.cast_le] using
        (G.degree_le_maxDegree v).trans hΔ
    have hh := F_count G (fun _ => range q) (fun _ => 0) ε δ
      (fun _ _ => ⟨le_rfl, zero_le_one⟩) hL hε hε1 hδ hδ1
    rw [card_eq] at hh
    refine ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.trans ?_⟩
    have hu : (univ.biUnion (fun _ : V => range q)).card ≤ q := by
      simpa using (Finset.card_le_card (show univ.biUnion (fun _ : V => range q) ⊆ range q
        from fun _ hx => (mem_biUnion.mp hx).choose_spec.2))
    have hle : ((univ.biUnion (fun _ : V => range q)).card : ℝ) ≤
        2 * G.edgeFinset.card / (ε : ℝ) :=
      (Nat.cast_le.mpr hu).trans ((le_div_iff₀ he).mpr (by rwa [mul_comm]))
    unfold budget
    gcongr

#print axioms CountClaims.F_count
#print axioms CountClaims.C
end CountClaims

end
