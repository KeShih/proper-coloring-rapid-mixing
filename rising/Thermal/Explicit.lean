import Thermal.Evolution
/-! One statement of the Gibbs law, the heat bath and entropy for all
temperatures, including the proper-coloring endpoint. -/
open Finset Potts ColoringFiveQuarters Function
open Optimal (phi)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (B : ℝ)

/-- At zero temperature only proper colorings have positive weight. -/
def states := if B = 0 then Ω G (unifList q) else space V q

def weight (x : V → ℕ) := B ^ (mono G x).card

def gibbs (x : V → ℕ) :=
  weight G B x / ∑ y ∈ states G q B, weight G B y

def expect (f : (V → ℕ) → ℝ) :=
  (∑ y ∈ states G q B, weight G B y * f y) / ∑ y ∈ states G q B, weight G B y

/-- Each monochromatic edge created by the candidate color costs one factor B. -/
def resample (i : V) (f : (V → ℕ) → ℝ) (x : V → ℕ) :=
  (∑ a ∈ range q, score B (G.neighborFinset i) x a * f (update x i a)) /
    norm G q B x i

def heat (x y : V → ℕ) :=
  (∑ i, resample G q B i (fun z => if z = y then 1 else 0) x) / (Fintype.card V : ℝ)

def distance (t : ℕ) (x : V → ℕ) :=
  (1/2 : ℝ) * ∑ y ∈ states G q B,
    |markovPow (states G q B) (heat G q B) t x y - gibbs G q B y|

def EntropyBound (C : ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ states G q B, 0 ≤ f x) →
    expect G q B (fun x => phi (f x)) - phi (expect G q B f) ≤
      C * ∑ i, expect G q B (fun x => phi (f x) - phi (resample G q B i f x))

variable {G q B} {x y : V → ℕ}

lemma states_positive (hB : 0 < B) : states G q B = space V q := if_neg hB.ne'

lemma expect_positive (hB : 0 < B) (f : (V → ℕ) → ℝ) :
    expect G q B f = E (law G hB) (space V q) f := by
  rw [expect,states_positive hB]
  rfl

lemma entropy_positive (hB : 0 < B) {C : ℝ} (h : AT (law G hB) q C) :
    EntropyBound G q B C := by
  intro f hf
  rw [states_positive hB] at hf
  simp only [expect_positive hB]
  apply (h f hf).trans_eq
  congr 1
  refine sum_congr rfl fun i _ => E_congr _ _ fun x hx => ?_
  rw [avg_eq G hB hx]
  rfl

lemma heat_positive (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B)
    (hx : x ∈ space V q) (y : V → ℕ) :
    heat G q B x y = step (law G hB) q (fun z => if z = y then 1 else 0) x := by
  unfold heat step
  congr 1
  exact sum_congr rfl fun i _ => (avg_eq G hB hx i (fun z => if z = y then 1 else 0)).symm

end Thermal
