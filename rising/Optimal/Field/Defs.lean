import Optimal.Base
import Potts.Sampling.Gap

open Finset ColoringFiveQuarters Potts Potts.Sampling

noncomputable section
namespace Optimal.Field

variable {V : Type} [Fintype V] [DecidableEq V]

def active (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (i : V) (a b : ℕ) : Finset (V → ℕ) :=
  (Ω G A).filter (fun x => ∃ D ∈ Potts.trees G A x a b, i ∈ D)

def marg (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (A : V → Finset ℕ) (p : ℕ) (i : V) (a : ℕ) : ℝ :=
  ∑ x ∈ (supp G β 0 A p).filter (fun x => x i = a), weight G β 0 A p x

def activity (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (A : V → Finset ℕ) (i : V) (a b : ℕ) : ℝ :=
  ∑ F ∈ flags G, prior G β 0 F * ((active (hard F.1) A i a b).card : ℝ)

end Optimal.Field
