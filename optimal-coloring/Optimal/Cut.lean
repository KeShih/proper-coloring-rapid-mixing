import Optimal.Structure
open Finset
namespace Optimal
variable {V : Type} [Fintype V] [DecidableEq V]

def NoCut (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ a : Finset V, a ⊆ s → a.Nonempty → (s \ a).Nonempty →
    ∃ i ∈ a, ∃ j ∈ s \ a, G.Adj i j

end Optimal
