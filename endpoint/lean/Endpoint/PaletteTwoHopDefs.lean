import Endpoint.Pinning

/-! # Singleton paths and their redraw probabilities -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)

abbrev pal (x : V → C) (s : V) := avail G (fun _ => P) x s
abbrev A (x : V → C) (s : V) := availCard G (fun _ => P) x s
def Q (s w : V) := G.neighborFinset w \ insert s (G.neighborFinset s)
def target (x : V → C) (s w : V) :=
  P \ (pal G P x s ∪ {x w, x s} ∪ (G.neighborFinset w ∩ G.neighborFinset s).image x)
def b (x : V → C) (s w : V) := (target G P x s w ∩ pal G P x w).card
def F (x : V → C) (s w : V) : ℝ := (b G P x s w : ℝ) / A G P x w
def taper (r : ℝ) (x : V → C) (s : V) := Real.exp (-max ((A G P x s : ℝ) - r) 0)

variable (S : Finset V)
def contacts (s : V) := G.neighborFinset s ∩ S
def outside (s : V) := (G.neighborFinset s \ S).card
def ends (s w : V) := Q G s w ∩ S
def paths (x : V → C) (s w : V) := (ends G S s w).filter fun l =>
  b G P x s w ≤ A G P x s ∧ x l ∈ target G P x s w ∧
    ∀ i ∈ G.neighborFinset w, x i = x l → i = l
def good (x : V → C) (s w : V) := (paths G P S x s w).filter fun l =>
  A G P x s ≤ 2 * A G P x l

def H (s : V) : ℝ := ∑ w ∈ contacts G S s, ((ends G S s w).card : ℝ)
def U (x : V → C) (s : V) : ℝ := ∑ w ∈ contacts G S s, ((paths G P S x s w).card : ℝ)
def Uplus (x : V → C) (s : V) : ℝ := ∑ w ∈ contacts G S s, ((good G P S x s w).card : ℝ)
def Ftot (x : V → C) (s : V) : ℝ := ∑ w ∈ contacts G S s, F G P x s w
def low (r : ℝ) (x : V → C) := S.filter fun s => (A G P x s : ℝ) ≤ 2 * r
def Phi (r : ℝ) (x : V → C) := ∑ s ∈ S, taper G P r x s
def test (f : (V → C) → ℝ) (g : (V → C) → ℝ) :=
  finE (Ω G (fun _ => P)) fun x => f x ^ 2 * g x
def energy (f : (V → C) → ℝ) :=
  ∑ s, finNormSq (Ω G (fun _ => P)) (Qv G (fun _ => P) s f)

end
end Endpoint.TwoHop
