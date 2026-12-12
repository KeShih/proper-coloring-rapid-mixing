import Endpoint.PaletteFloorIncomingLightCount
import Endpoint.PaletteFloorIncomingLightTransfer

/-! # Whole-class exchanges produce a defective contact at the parent -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.PaletteSwap
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {Y : Finset V} {v : V}

def islandContacts (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (Y : Finset V) :
    Finset ↥Y := univ.filter fun j => G.Adj v j.val

lemma islandContacts_card :
    (islandContacts G v Y).card = (G.neighborFinset v ∩ Y).card := by
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp hi).2,i.property⟩
  · intro i _ j _ e
    exact Subtype.ext e
  · intro j hj
    obtain ⟨hn,hy⟩ := mem_inter.mp hj
    exact ⟨⟨j,hy⟩,mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset ..).mp hn⟩,rfl⟩

def lightChoices (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) (Y : Finset V)
    (l : ↥Y) (s : V → ℕ) (x : ↥Y → ℕ) :=
  choices (range q) (exteriorList G (range q) Y s) (islandContacts G v Y)
    (avail G (unifList q) (paste Y s x) v) x l

lemma light_defect {l : ↥Y} {x : ↥Y → ℕ} {s : V → ℕ} {a : ℕ}
    (hv : G.Adj v l.val) (ha : a ∈ lightChoices G q v Y l s x) :
    l.val ∈ defects (G.neighborFinset v) (range q) (paste Y s (swap x l a)) := by
  obtain ⟨hp, hf, hu, _⟩ := donor_spec ha
  have hex : ¬ ∀ j, G.Adj v j → paste Y s x j ≠ a :=
    fun h => hf (mem_filter.mpr ⟨hp,h⟩)
  push Not at hex
  obtain ⟨j,hj,he⟩ := hex
  have ho : j ∉ Y := by
    intro hy
    exact hu (mem_image.mpr ⟨⟨j,hy⟩, mem_filter.mpr ⟨mem_univ _, hj⟩,
      by simpa only [paste, dif_pos hy] using he⟩)
  refine mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hv,
    Or.inr ⟨j, (G.mem_neighborFinset ..).mpr hj, fun e => ho (e.symm ▸ l.property), ?_⟩⟩
  rw [paste_out Y s _ j ho] at he ⊢
  rw [paste_in, swap_at, he]

end
end Endpoint.PaletteFloor
