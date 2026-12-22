import Endpoint.MultiLeafCost
import Endpoint.MultiLeafCount

/-! # Transport of a pair through a deleted leaf

For each extension, record the map from child components to parent
components. It preserves mass. Its spare agrees after summing over
extensions, for each tree whose colours belong to the pair.
-/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ) (v : V)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (fun i : Y => L (Subtype.val i))
local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {u // u ∈ Ω (support (delete M v)) J}
local notation "π" => (offCenter (M := M) (L := L) v)

private theorem one_in_pair (i : Y) (hn : ∀ j, M.support.Adj v j ↔ j = i.val)
    (u : U) {p : Finset ℕ} (hp : p.card = 2) (hL : p ⊆ L v) (hi : u.val i ∈ p) :
    ∑ s ∈ fiber π u, (if s.val v ∈ p then (1 : ℝ) else 0) = 1 := by
  let F := fun a : ℕ => if a ∈ p then (1 : ℝ) else 0
  have h : ∑ s ∈ fiber π u, F (s.val v) = ∑ a ∈ M.extensionColors L v u, F a := by
    rw [← sum_coe_sort (fiber π u), ← sum_coe_sort (M.extensionColors L v u)]
    exact Equiv.sum_comp (M.offCenterEquiv L v u) (fun a => F a.val)
  refine h.trans ?_
  rw [extensionColors_leaf M L v i hn]
  unfold F
  rw [← sum_filter]
  have he : ((L v).erase (u.val i)).filter (· ∈ p) = p.erase (u.val i) := by
    ext a
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hL h.2⟩, h.2⟩⟩
  simp [he, card_erase_of_mem hi, hp]

private theorem leaf_mult (hd : M.degree v = 1) (x : Y)
    (hn : ∀ j, M.support.Adj v j ↔ j = x.val) (j : V) :
    M.mult v j = if j = x.val then 1 else 0 := by
  have hb : M.mult v j ≤ M.degree v :=
    single_le_sum (f := M.mult v) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have ha : 0 < M.mult v j ↔ j = x.val := hn j
  split
  · rename_i he
    exact le_antisymm (hb.trans hd.le) (ha.mpr he)
  · rename_i he
    exact Nat.eq_zero_of_not_pos (mt ha.mp he)

private theorem leaf_spares (hd : M.degree v = 1) (x : Y)
    (hn : ∀ j, M.support.Adj v j ↔ j = x.val) (d : Finset Y) :
    ∑ i ∈ includeSet v d, M.spare L i =
      (∑ i ∈ d, (N).spare J i) - if x ∈ d then 1 else 0 := by
  have eq (i : Y) : (N).spare J i =
      M.spare L i.val + if i = x then 1 else 0 := by
    rw [spare_delete, M.symm, M.leaf_mult v hd x hn]
    simp [Subtype.ext_iff]
  rw [sum_includeSet]
  simp_rw [eq, sum_add_distrib]
  simp

/-- A simultaneous transport identity for all multipliers, with
mass preservation and exact cancellation of the signed spare change. -/
theorem leaf_map {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    {w : V → ℝ} (hw : w v = 0) (τ : Y → ℕ)
    (g : U → ℝ) (u : U) {p : Finset ℕ} (hp : p ∈ T.powersetCard 2) :
    ∃ F : X → Finset Y → Finset V,
    (∀ s ∈ fiber π u, ∀ W : Finset (Finset V) → ℝ,
      mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) W (g ∘ π) s =
      mix ((N).rows J τ) ((N).pairRows J τ p) (fun k => ((N).trees J τ k).image (F s)) W g u) ∧
    (∀ s d, ∑ i ∈ F s d, w i = ∑ i ∈ d, w i.val) ∧
    (∀ d, (∀ i ∈ d, u.val i ∈ p) →
      ∑ s ∈ fiber π u, ∑ i ∈ F s d, M.spare L i =
        M.spare L v * ∑ i ∈ d, (N).spare J i) := by
  obtain ⟨hpt, hp2⟩ := mem_powersetCard.mp hp
  have hcol (s : X) (hs : s ∈ fiber π u) (i : Y) : s.val i.val = u.val i :=
    congrArg (fun y : U => y.val i) (mem_filter.mp hs).2
  have he (s : X) (y : U) (hc : ∀ i : Y, s.val i.val = y.val i) :
      (g ∘ π) s = g y := congrArg g (Subtype.ext (funext hc))
  have hc := M.leaf_count L v hL hcase u
  rcases hcase with hd | ⟨hd, hl⟩
  · have hz (j) : M.mult v j = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := M.mult v) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hd.le)
    refine ⟨fun _ => includeSet v, ?_, fun _ d => sum_includeSet v d w, ?_⟩
    · intro s hs W
      exact passive_mix M v L J σ τ hp2 W (g ∘ π) g (fun s y h => he s y h.color)
        (passive_isolated (hcol s hs) fun i hi => by simp [hz] at hi)
    · intro d _
      have hi (i : Y) : (N).spare J i = M.spare L i.val := by
        rw [spare_delete, M.symm, hz, Nat.cast_zero, add_zero]
      simp only [sum_includeSet, hi, sum_const, nsmul_eq_mul, hc]
  · obtain ⟨x, hn⟩ := M.unique_leaf_neighbor v hd
    have hpl : p ⊆ L v := hl.symm ▸ hpt
    let F := fun s : X => if s.val v ∈ p ∧ u.val x ∈ p then leafSet v x else includeSet v
    refine ⟨F, ?_, ?_, ?_⟩
    · intro s hs W
      dsimp only [F]
      split
      · rename_i ht
        refine leaf_mix M v x L σ τ hp2 hpl W (g ∘ π) g (fun s y h => he s y h.color)
          ⟨hcol s hs, ht.1, ?_, ?_⟩
        · intro i
          rw [hn]
          exact and_iff_left_of_imp fun h => by rw [h, hcol s hs]; exact ht.2
        · rw [M.leaf_mult v hd x hn, if_pos rfl]
      · rename_i ht
        refine passive_mix M v L J σ τ hp2 W (g ∘ π) g (fun s y h => he s y h.color) ?_
        by_cases hv : s.val v ∈ p
        · refine passive_isolated (hcol s hs) ?_
          intro i hi
          rw [(hn i).mp hi, hcol s hs]
          exact fun h => ht ⟨hv, h⟩
        · exact passive_outside (hcol s hs) hv
    · intro s d
      dsimp only [F]
      split
      · exact mass_leafSet x d hw
      · exact sum_includeSet v d w
    · intro d hpair
      have hsp : M.spare L v = 2 := by rw [spare, hl, hd, hT]; norm_num
      by_cases hx : x ∈ d
      · have heq (s : X) : (∑ i ∈ F s d, M.spare L i) =
            (∑ i ∈ d, (N).spare J i) - 1 + (if s.val v ∈ p then (1 : ℝ) else 0) * 2 := by
          simp only [F, hpair x hx, and_true]
          split
          · rw [leafSet, if_pos hx, sum_insert (notMem_includeSet _ _), hsp,
              M.leaf_spares L v hd x hn, if_pos hx]
            ring
          · rw [M.leaf_spares L v hd x hn, if_pos hx]
            ring
        simp_rw [heq]
        rw [sum_add_distrib, ← sum_mul, M.one_in_pair L v x hn u hp2 hpl (hpair x hx),
          sum_const, nsmul_eq_mul, hc, hsp]
        ring
      · have heq (s : X) : F s d = includeSet v d := by
          unfold F
          split <;> simp [leafSet, hx]
        simp_rw [heq, M.leaf_spares L v hd x hn, if_neg hx, sub_zero]
        rw [sum_const, nsmul_eq_mul, hc]

end Endpoint.Multi
