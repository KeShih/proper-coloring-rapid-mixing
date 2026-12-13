import Potts.Forest.BridgeModes

/-! # Bridge to the endpoint Walsh modes, II: sums over modes

For a proper coloring `x`, the endpoint catalog entries whose cube contains
`x` correspond to the unordered label pairs `a < b` of the palette: the entry
of a pair has the base point `base x a' b'`, where `a' = pick a b` and `b'`
is the other label. The nonempty masks of that entry correspond to the
nonempty subfamilies of the active trees of `x`. Hence a sum over all modes
of a quantity supported on the modes through `x` is a sum over pairs and
subfamilies, as in the definition of `gen`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace CubeCalc

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ} {σ₀ : V → ℕ}

/-- Summing over nonempty masks is summing over subfamilies, when the
empty family contributes zero. -/
theorem sum_mask {K : Finset (Finset V)} (F : Finset (Finset V) → ℝ) (h0 : F ∅ = 0) :
    ∑ T : Endpoint.Walsh.Mask ↥K, F (toSet T.val) = ∑ U ∈ K.powerset, F U := by
  rw [← sum_toSet F, ← Finset.sum_subtype (univ.filter fun t : ↥K → Bool => ∃ D, t D = true)
    (by simp) (fun t => F (toSet t)), sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rfl
  · rw [toSet_eq_empty h, h0]

theorem pick_eq_minmax (a b : ℕ) :
    Endpoint.Pinning.Cube.pick a b = Endpoint.Pinning.Cube.pick (min a b) (max a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Endpoint.Pinning.Cube.pick_comm]

theorem catalog_mem_palette (j : (cubes H L σ₀).J) :
    j.val.2.1 ∈ palette L ∧ j.val.2.2 ∈ palette L := by
  classical
  have h := mem_filter.mp j.property
  exact mem_product.mp (mem_product.mp h.1).2

/-- The catalog entries through `x` correspond to the label pairs. -/
theorem sum_catalog {x : V → ℕ} (hx : x ∈ Ω H L) (G : ℕ → ℕ → ℝ)
    (hG : ∀ a b, G a b = G b a) :
    ∑ j : (cubes H L σ₀).J,
        (if j.val.1 = Endpoint.Pinning.Cube.base H L univ x j.val.2.1 j.val.2.2 then
          G j.val.2.1 j.val.2.2 else 0) =
      ∑ p ∈ pairs L, G p.1 p.2 := by
  have hGm : ∀ a b, G a b = G (min a b) (max a b) := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hG]
  have cond_of : ∀ j : (cubes H L σ₀).J,
      (if j.val.1 = Endpoint.Pinning.Cube.base H L univ x j.val.2.1 j.val.2.2 then
        G j.val.2.1 j.val.2.2 else 0) ≠ 0 →
      j.val.1 = Endpoint.Pinning.Cube.base H L univ x j.val.2.1 j.val.2.2 := by
    intro j hj
    by_contra h
    exact hj (if_neg h)
  refine sum_bij_ne_zero (fun j _ _ => (min j.val.2.1 j.val.2.2, max j.val.2.1 j.val.2.2))
    ?_ ?_ ?_ ?_
  · intro j _ _
    obtain ⟨ha, hb⟩ := catalog_mem_palette j
    have hne := (Endpoint.Pinning.Cube.spec j).2.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases min_choice j.val.2.1 j.val.2.2 with h | h <;> rw [h] <;> assumption
    · rcases max_choice j.val.2.1 j.val.2.2 with h | h <;> rw [h] <;> assumption
    · exact min_lt_max.mpr hne
  · intro j _ hj k _ hk he
    have hcj := cond_of j hj
    have hck := cond_of k hk
    have hpj := (Endpoint.Pinning.Cube.spec j).2.2.1
    have hpk := (Endpoint.Pinning.Cube.spec k).2.2.1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only at h1 h2
    have ha : j.val.2.1 = k.val.2.1 := by
      rw [← hpj, ← hpk, pick_eq_minmax, pick_eq_minmax k.val.2.1, h1, h2]
    have hb : j.val.2.2 = k.val.2.2 := by
      have e1 := min_add_max j.val.2.1 j.val.2.2
      have e2 := min_add_max k.val.2.1 k.val.2.2
      omega
    apply Subtype.ext
    exact Prod.ext (by rw [hcj, hck, ha, hb]) (Prod.ext ha hb)
  · intro p hp hGp
    obtain ⟨hprod, hlt⟩ := mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := mem_product.mp hprod
    obtain ⟨a', ha'⟩ : ∃ a', a' = Endpoint.Pinning.Cube.pick p.1 p.2 := ⟨_, rfl⟩
    have hcases : (a' = p.1 ∧ p.1 + p.2 - a' = p.2) ∨ (a' = p.2 ∧ p.1 + p.2 - a' = p.1) := by
      rcases Endpoint.Pinning.Cube.pick_mem p.1 p.2 with h | h
      · left; omega
      · right; omega
    obtain ⟨b', hb'⟩ : ∃ b', b' = p.1 + p.2 - a' := ⟨_, rfl⟩
    rw [← hb'] at hcases
    have hab' : a' ≠ b' := by rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hpick : Endpoint.Pinning.Cube.pick a' b' = a' := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ← ha', h1]
      · rw [h1, h2, Endpoint.Pinning.Cube.pick_comm, ← ha', h1]
    have hpal : a' ∈ palette L ∧ b' ∈ palette L := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨by assumption, by assumption⟩
    have hxp : x ∈ Endpoint.Pinning.pinned H L univ σ₀ := by rw [pinned_univ]; exact hx
    have hmem : (Endpoint.Pinning.Cube.base H L univ x a' b', a', b') ∈
        Endpoint.Pinning.Cube.catalog H L univ σ₀ := by
      classical
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Endpoint.Pinning.Cube.legal hxp _,
        mem_product.mpr hpal⟩, hab', hpick, Endpoint.Pinning.Cube.canonical _ hab'⟩
    have hGab : G a' b' = G p.1 p.2 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, hG]
    refine ⟨⟨(Endpoint.Pinning.Cube.base H L univ x a' b', a', b'), hmem⟩, mem_univ _, ?_, ?_⟩
    · change (if Endpoint.Pinning.Cube.base H L univ x a' b' =
          Endpoint.Pinning.Cube.base H L univ x a' b' then G a' b' else 0) ≠ 0
      rw [if_pos rfl, hGab]
      exact hGp
    · change (min a' b', max a' b') = p
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, min_eq_left hlt.le, max_eq_right hlt.le]
      · rw [h1, h2, min_eq_right hlt.le, max_eq_left hlt.le]
  · intro j _ hj
    rw [if_pos (cond_of j hj)]
    exact hGm _ _

/-- A sum over all modes of a quantity supported on the modes whose cube
contains `x` is a sum over label pairs and subfamilies of active trees. -/
theorem sum_modes {x : V → ℕ} (hx : x ∈ Ω H L) (Φ : ℕ → ℕ → Finset (Finset V) → ℝ)
    (hΦ0 : ∀ a b, Φ a b ∅ = 0) (hΦ : ∀ a b S, Φ a b S = Φ b a S) :
    ∑ k : Endpoint.Walsh.Mode (cubes H L σ₀),
        (if k.1.val.1 = Endpoint.Pinning.Cube.base H L univ x k.1.val.2.1 k.1.val.2.2 then
          Φ k.1.val.2.1 k.1.val.2.2 (toSet k.2.val) else 0) =
      ∑ p ∈ pairs L, ∑ S ∈ (trees H L x p.1 p.2).powerset, Φ p.1 p.2 S := by
  have hG : ∀ a b, (fun a b => ∑ S ∈ (trees H L x a b).powerset, Φ a b S) a b =
      (fun a b => ∑ S ∈ (trees H L x a b).powerset, Φ a b S) b a := by
    intro a b
    simp only
    rw [trees_comm x a b]
    exact sum_congr rfl fun S _ => hΦ a b S
  rw [Fintype.sum_sigma, ← sum_catalog (σ₀ := σ₀) hx _ hG]
  refine sum_congr rfl fun j _ => ?_
  by_cases hc : j.val.1 = Endpoint.Pinning.Cube.base H L univ x j.val.2.1 j.val.2.2
  · simp only [if_pos hc]
    have htz : trees H L j.val.1 j.val.2.1 j.val.2.2 = trees H L x j.val.2.1 j.val.2.2 := by
      obtain ⟨U, hU, hb⟩ := base_eq_flip (H := H) (L := L) x j.val.2.1 j.val.2.2
      rw [hc, hb, trees_flip hU]
    calc ∑ T : Endpoint.Walsh.Mask ((cubes H L σ₀).I j),
          Φ j.val.2.1 j.val.2.2 (toSet T.val)
        = ∑ U ∈ (trees H L j.val.1 j.val.2.1 j.val.2.2).powerset, Φ j.val.2.1 j.val.2.2 U :=
          sum_mask (K := trees H L j.val.1 j.val.2.1 j.val.2.2) _ (hΦ0 _ _)
      _ = _ := by rw [htz]
  · simp only [if_neg hc, sum_const_zero]

end

end CubeCalc

end Potts
