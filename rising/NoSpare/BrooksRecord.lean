import NoSpare.BrooksSwap
import NoSpare.Partition

/-! # Bounded records and blank proliferation for ordinary colorings

A repair fills one blank after an optional swap, an optional recoloring
and an optional swap. The record names the blank and, for each step, its
seed and the old color. Decoding inverts the fill, then the steps in
reverse order, so the repair is injective into pairs of a partial coloring
with one fewer blank and a record.
-/

open Finset ColoringFiveQuarters

namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ}

omit [DecidableRel G.Adj] in
private theorem undoSwap_of {y z : V → ℕ} (h : Swap G q y z) :
    ∃ o, undoSwap G q z o = y := by
  rcases h with rfl | ⟨i, c, hi, _, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (i, ⟨y i, hi⟩), kempeFlip_invol G y i c⟩

omit [Fintype V] in
private theorem undoChange_of {x y : V → ℕ} (h : One q x y) :
    ∃ o, undoChange q y o = x := by
  rcases h with rfl | ⟨i, c, hi, _, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (i, ⟨x i, hi⟩), by simp [undoChange]⟩

/-- Every blank of a partial coloring can be filled with a decodable record. -/
theorem repair (hq : 3 ≤ q) (hΔ : ∀ i, G.degree i ≤ q) (hcl : G.CliqueFree (q + 1))
    {x : V → ℕ} (hx : x ∈ Ω G (ordFull q)) {v : V} (hv : v ∈ blanks q x) :
    ∃ y ∈ Ω G (ordFull q), blanks q y = (blanks q x).erase v ∧
      ∃ r : Code V q, decode G q y r = x := by
  have hv' : x v = blank q v := mem_blanks.mp hv
  obtain ⟨x₁, hs₁, -, hb₁, y, z, hy, hz, hzΩ, hbz, a, ha, hf⟩ :=
    exists_short hq hΔ hcl hx hv'
  obtain ⟨hfill, hbf⟩ := change_ok hzΩ ha hf
  have hzv : z v = blank q v := mem_blanks.mp (by rw [hbz, hb₁]; exact hv)
  refine ⟨_, hfill, by rw [hbf, hbz, hb₁], ?_⟩
  obtain ⟨o₁, e₁⟩ := undoSwap_of hs₁
  obtain ⟨o₂, e₂⟩ := undoChange_of hy
  obtain ⟨o₃, e₃⟩ := undoSwap_of hz
  refine ⟨(v, o₁, o₂, o₃), ?_⟩
  simp only [decode]
  rw [Function.update_idem, ← hzv, Function.update_eq_self, e₃, e₂, e₁]

/-- Blank proliferation of ordinary colorings, with ratio the number of records. -/
theorem ord_proliferation (hq : 3 ≤ q) (hΔ : ∀ i, G.degree i ≤ q)
    (hcl : G.CliqueFree (q + 1)) :
    Proliferation G (unifList q) q (Fintype.card (Code V q)) := by
  classical
  intro k
  have hsub : level G (unifList q) q (k + 1) ⊆
      (level G (unifList q) q k ×ˢ (univ : Finset (Code V q))).image
        (fun p => decode G q p.1 p.2) := by
    intro x hx
    obtain ⟨hxΩ, hcard⟩ := mem_filter.mp hx
    obtain ⟨v, hv⟩ : (blanks q x).Nonempty := card_pos.mp (by rw [hcard]; omega)
    obtain ⟨y, hyΩ, hby, r, hr⟩ := repair hq hΔ hcl hxΩ hv
    refine mem_image.mpr
      ⟨(y, r), mem_product.mpr ⟨mem_filter.mpr ⟨hyΩ, ?_⟩, mem_univ _⟩, hr⟩
    rw [hby, card_erase_of_mem hv, hcard]
    rfl
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_product, card_univ] at hle
  rw [mul_comm]
  exact_mod_cast hle

end NoSpare.Brooks
