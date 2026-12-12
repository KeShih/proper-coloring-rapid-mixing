import Endpoint.TwoLeafActive
import Endpoint.LeafEnergyCharge

/-! # Spare loss on a surviving component of a two-color leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube
open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L L' : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {a b c α β γ : ℕ} {d : Finset V}
  {x : ↥(pinned G L s σ)}
  {y : ↥(pinned (G.deleteIncidenceSet v) L' (s.erase v) (Function.update σ v c))}

private lemma survives (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hp : ({a,b} : Finset ℕ) ∈ T.powersetCard 2) (hd : Active G L s x.val a b d)
    (hxy : Match G L L' s σ T e v c i γ {a,b} x y) (hd' : (d.erase v).Nonempty)
    (j : V) (hj : j ∈ d.erase v) : L' j = L j := by
  have hab : a ≠ b := by
    intro he
    have hcard := (mem_powersetCard.mp hp).2
    simp [he] at hcard
  have hact := (active_transfer hv hn hab (mem_powersetCard.mp hp).1 hxy
    (notMem_erase v d) hd').mp (by
      by_cases h : v ∈ d
      · exact Or.inr (by rw [insert_erase h]; exact hd)
      · exact Or.inl (by rw [erase_eq_of_notMem h]; exact hd))
  rcases hxy.2.2.2 with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rfl
  · have hji : j ≠ i := fun he => ((active_pinList hab _).mp hact).2 (he ▸ hj)
    simp [pinList,hji]

private lemma survivor_sum (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hp : ({a,b} : Finset ℕ) ∈ T.powersetCard 2) (hd : Active G L s x.val a b d)
    (hxy : Match G L L' s σ T e v c i γ {a,b} x y) (hd' : (d.erase v).Nonempty) :
    (∑ j ∈ d.erase v, localSpare G L s σ T e j) =
      (∑ j ∈ d.erase v, localSpare (G.deleteIncidenceSet v) L' (s.erase v)
        (Function.update σ v c) T (Function.update e v (some c)) j) -
      (if i ∈ d.erase v then (1 : ℝ) else 0) := by
  let r := localSpare (G.deleteIncidenceSet v) L' (s.erase v)
    (Function.update σ v c) T (Function.update e v (some c))
  have hvs := (live_of_key hv (⟨x,mem_sector.mpr hxy.1⟩ : ↥(sector G L s σ T e))).1
  have hsite (j : V) (hj : j ∈ d.erase v) :
      localSpare G L s σ T e j = r j - (if j = i then 1 else 0) := by
    have he := Isolated.free_of_active (x := x) hxy.1 (mem_powersetCard.mp hp).1 hd _
      (mem_erase.mp hj).2
    have hiff : G.Adj v j ↔ j = i := by
      have hm : j ∈ sectorNeighbors G s e v ↔ G.Adj v j := by
        simp [sectorNeighbors,hd.1 (mem_erase.mp hj).2,he]
      rw [hn,mem_singleton] at hm
      exact hm.symm
    have hL := survives hv hn hp hd hxy hd' j hj
    rw [child_spare hvs hv (mem_erase.mp hj).1 he c]
    simp only [hiff,r,localSpare,Pinning.residual,hL]
  rw [sum_congr rfl hsite,sum_sub_distrib]
  simp [r]

private lemma third_mem (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hl : residual G L s σ v ∩ T = {α,β}) (hat : α ≠ β) (hT : T = {α,β,γ})
    (hp : ({a,b} : Finset ℕ) ∈ T.powersetCard 2) (hd : Active G L s x.val a b d)
    (hx : extKey s T x.val = e) (hv' : v ∉ d) (hi : i ∈ d) :
    γ ∈ ({a,b} : Finset ℕ) := by
  by_contra hg
  have hsub : ({a,b} : Finset ℕ) ⊆ {α,β} := by
    intro z hz
    have h := (mem_powersetCard.mp hp).1 hz
    rw [hT, mem_insert, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · simp
    · simp
    · contradiction
  have he : ({a,b} : Finset ℕ) = {α,β} := by
    exact eq_of_subset_of_card_le hsub (by rw [(mem_powersetCard.mp hp).2]; simp [hat])
  have hvp := (live_mem_residual hv (⟨x,mem_sector.mpr hx⟩ : ↥(sector G L s σ T e))).2
  have hvi : i ∈ sectorNeighbors G s e v := by simp [hn]
  rw [hl, ← he] at hvp
  exact hv' (hd.2.2.2 _ hi _ (mem_filter.mp hvi).2.1.symm (by simpa using hvp))

/-- A surviving tree loses one unit of spare precisely when it contains
the neighbor and the pair includes the third color. -/
theorem charge_local (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hl : residual G L s σ v ∩ T = {α,β}) (hat : α ≠ β)
    (hγ : γ ∈ T ∧ γ ∉ ({α,β} : Finset ℕ)) (hT : T = {α,β,γ})
    (hp : ({a,b} : Finset ℕ) ∈ T.powersetCard 2) (hd : Active G L s x.val a b d)
    (hxy : Match G L L' s σ T e v c i γ {a,b} x y) (hd' : (d.erase v).Nonempty) :
    (∑ j ∈ d, localSpare G L s σ T e j) =
      (∑ j ∈ d.erase v, localSpare (G.deleteIncidenceSet v) L' (s.erase v)
        (Function.update σ v c) T (Function.update e v (some c)) j) -
      (if γ ∈ ({a,b} : Finset ℕ) ∧ i ∈ d.erase v then (1 : ℝ) else 0) := by
  have hsurv := survivor_sum hv hn hp hd hxy hd'
  by_cases h : v ∈ d
  · have hg : γ ∉ ({a,b} : Finset ℕ) := by
      intro hγp
      have hγr := (available_pair (x := x) hd h) hγp
      exact hγ.2 (hl ▸ mem_inter.mpr ⟨hγr,hγ.1⟩)
    have ht : (G.induce (↑(insert v (d.erase v)) : Set V)).IsTree := by
      rw [insert_erase h]
      exact hd.2.1
    obtain ⟨j,hj,hvj⟩ := Leaf.has_neighbor (G := G) (notMem_erase _ _) hd' ht
    have hej := Isolated.free_of_active (x := x) hxy.1 (mem_powersetCard.mp hp).1 hd _
      (mem_erase.mp hj).2
    have hm : j ∈ sectorNeighbors G s e v :=
      mem_filter.mpr ⟨hd.1 (mem_erase.mp hj).2,hvj,hej⟩
    have hi : i ∈ d.erase v := (mem_singleton.mp (hn ▸ hm)) ▸ hj
    have hsp : localSpare G L s σ T e v = 1 := by
      rw [localSpare_live hv,hl,hn]
      norm_num [hat]
    rw [← sum_erase_add _ _ h, hsurv, if_pos hi, hsp, if_neg (fun h => hg h.1)]
    ring
  · have he : (∑ j ∈ d, localSpare G L s σ T e j) =
        ∑ j ∈ d.erase v, localSpare G L s σ T e j := by rw [erase_eq_of_notMem h]
    rw [he, hsurv]
    by_cases hi : i ∈ d.erase v
    · have hg := third_mem (x := x) hv hn hl hat hT hp hd hxy.1 h (mem_erase.mp hi).2
      rw [if_pos hi, if_pos ⟨hg,hi⟩]
    · simp [hi]

end Endpoint.Palette.TwoLeaf
