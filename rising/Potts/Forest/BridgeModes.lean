import Potts.Forest.Energy

/-! # Bridge to the endpoint Walsh modes, I: single modes

The endpoint package indexes the Walsh modes of the pinned coloring space
by a catalog of cube base points with an oriented label pair, together with
a nonempty Boolean mask on the active trees of the base point. With live set
`univ`, this file identifies, for a single mode, its row values, its
coefficient, its marked trees and its minimum mass with the state-coordinate
objects `chi`, `hat`, `trees` and `mmin` of `Potts.Forest.Defs`.

The pinning `σ₀` is arbitrary: with live set `univ` the pinned space is the
whole coloring space `Ω H L`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace CubeCalc

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Boolean vectors on a family of trees -/

section ToSet

variable {K : Finset (Finset V)}

/-- The subfamily of `K` selected by a Boolean vector. -/
def toSet (t : ↥K → Bool) : Finset (Finset V) :=
  (univ.filter fun D => t D = true).map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_toSet {t : ↥K → Bool} {D : Finset V} :
    D ∈ toSet t ↔ ∃ h : D ∈ K, t ⟨D, h⟩ = true := by
  simp only [toSet, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨E, hE⟩, ht, rfl⟩
    exact ⟨hE, ht⟩
  · rintro ⟨hD, ht⟩
    exact ⟨⟨D, hD⟩, ht, rfl⟩

theorem val_mem_toSet {t : ↥K → Bool} {D : ↥K} : D.val ∈ toSet t ↔ t D = true := by
  rw [mem_toSet]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨D.property, h⟩⟩

theorem toSet_subset (t : ↥K → Bool) : toSet t ⊆ K := fun _ hD => (mem_toSet.mp hD).1

theorem toSet_injective : Function.Injective (toSet (K := K)) := by
  intro t u h
  funext D
  have e : D.val ∈ toSet t ↔ D.val ∈ toSet u := by rw [h]
  rw [val_mem_toSet, val_mem_toSet] at e
  cases ht : t D <;> cases hu : u D <;> simp_all

/-- The Boolean vector of a subfamily. -/
def ofSet (U : Finset (Finset V)) : ↥K → Bool := fun D => decide (D.val ∈ U)

theorem toSet_ofSet {U : Finset (Finset V)} (hU : U ⊆ K) : toSet (ofSet (K := K) U) = U := by
  ext D
  rw [mem_toSet]
  simp only [ofSet, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hU h, h⟩⟩

theorem toSet_eq_empty {t : ↥K → Bool} (h : ¬∃ D, t D = true) : toSet t = ∅ := by
  refine eq_empty_of_forall_notMem fun D hD => h ?_
  obtain ⟨hK, ht⟩ := mem_toSet.mp hD
  exact ⟨⟨D, hK⟩, ht⟩

theorem toSet_nonempty {t : ↥K → Bool} (h : ∃ D, t D = true) : (toSet t).Nonempty := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.val, val_mem_toSet.mpr hD⟩

/-- Summing over Boolean vectors is summing over subfamilies. -/
theorem sum_toSet (F : Finset (Finset V) → ℝ) :
    ∑ t : ↥K → Bool, F (toSet t) = ∑ U ∈ K.powerset, F U :=
  sum_bij (fun t _ => toSet t) (fun t _ => mem_powerset.mpr (toSet_subset t))
    (fun _ _ _ _ h => toSet_injective h)
    (fun U hU => ⟨ofSet U, mem_univ _, toSet_ofSet (mem_powerset.mp hU)⟩)
    (fun _ _ => rfl)

/-- The character of two selected subfamilies is a product of signs. -/
theorem chi_toSet (T t : ↥K → Bool) :
    chi (toSet T) (toSet t) = ∏ D, (if T D = true ∧ t D = true then (-1 : ℝ) else 1) := by
  rw [chi_eq_prod, show toSet T = (univ.filter fun D => T D = true).map
    ⟨Subtype.val, Subtype.val_injective⟩ from rfl, prod_map, prod_filter]
  refine prod_congr rfl fun D _ => ?_
  simp only [Function.Embedding.coeFn_mk, val_mem_toSet]
  by_cases hT : T D = true <;> by_cases ht : t D = true <;> simp [hT, ht]

end ToSet

/-! ### Orientations are flips -/

section Orient

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ} {x : V → ℕ} {a b : ℕ}

theorem orient_eq_flip (t : Endpoint.Pinning.Cube.Index H L univ x a b → Bool) :
    Endpoint.Pinning.Cube.orient t = flip x a b (toSet t) := by
  funext i
  unfold Endpoint.Pinning.Cube.orient
  rw [flip_apply]
  have h : (∃ D : Endpoint.Pinning.Cube.Index H L univ x a b, i ∈ D.val ∧ t D = true) ↔
      ∃ D ∈ toSet t, i ∈ D := by
    constructor
    · rintro ⟨D, hi, ht⟩
      exact ⟨D.val, val_mem_toSet.mpr ht, hi⟩
    · rintro ⟨D, hD, hi⟩
      obtain ⟨hK, ht⟩ := mem_toSet.mp hD
      exact ⟨⟨D, hK⟩, hi, ht⟩
  by_cases hc : ∃ D : Endpoint.Pinning.Cube.Index H L univ x a b, i ∈ D.val ∧ t D = true
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (mt h.mpr hc)]

/-- The canonical base point of the cube through `x` is a flip of `x`. -/
theorem base_eq_flip (x : V → ℕ) (a b : ℕ) :
    ∃ U ⊆ trees H L x a b, Endpoint.Pinning.Cube.base H L univ x a b = flip x a b U :=
  ⟨_, toSet_subset _, orient_eq_flip _⟩

end Orient

/-! ### Cube-typed computations

These lemmas are stated with the index types of `Endpoint.Pinning.Cube`
itself. The structure `Endpoint.Pinning.orientationCubes` is not reducible,
so the mode-level lemmas below transfer them with `exact` (default
transparency) rather than by rewriting. -/

section CubeTyped

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ} {σ₀ : V → ℕ}

/-- Orientation of the cube of a catalog entry is injective. -/
theorem orient_injective (j : Endpoint.Pinning.Cube.J H L univ σ₀) :
    Function.Injective (Endpoint.Pinning.Cube.orient (G := H) (L := L) (s := univ)
      (x := j.val.1) (a := j.val.2.1) (b := j.val.2.2)) := by
  intro t u h
  rw [orient_eq_flip, orient_eq_flip] at h
  exact toSet_injective (flip_injOn (Endpoint.Pinning.Cube.spec j).2.1
    (mem_coe.mpr (mem_powerset.mpr (toSet_subset t)))
    (mem_coe.mpr (mem_powerset.mpr (toSet_subset u))) h)

/-- A normalized Walsh row in state coordinates. -/
theorem row_eq {z : V → ℕ} {a b : ℕ} (T t : Endpoint.Pinning.Cube.Index H L univ z a b → Bool) :
    Endpoint.Walsh.row T t =
      chi (toSet T) (toSet t) / Real.sqrt (2 ^ (trees H L z a b).card) := by
  unfold Endpoint.Walsh.row
  rw [chi_toSet, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  congr 1
  · refine prod_congr rfl fun D _ => ?_
    unfold Endpoint.Walsh.sign
    cases T D <;> cases t D <;> simp
  · push_cast
    rfl

theorem row_ofSet {z : V → ℕ} {a b : ℕ} (T : Endpoint.Pinning.Cube.Index H L univ z a b → Bool)
    {U : Finset (Finset V)} (hU : U ⊆ trees H L z a b) :
    Endpoint.Walsh.row T (ofSet U) =
      chi (toSet T) U / Real.sqrt (2 ^ (trees H L z a b).card) := by
  rw [row_eq, toSet_ofSet hU]

/-- Pairing a normalized row with a function of the orientation gives `√N`
times the cube coefficient relative to the base point. -/
theorem sum_row_mul {z : V → ℕ} {a b : ℕ} (T : Endpoint.Pinning.Cube.Index H L univ z a b → Bool)
    (f : (V → ℕ) → ℝ) :
    ∑ t : Endpoint.Pinning.Cube.Index H L univ z a b → Bool,
        Endpoint.Walsh.row T t * f (Endpoint.Pinning.Cube.orient t) =
      Real.sqrt (2 ^ (trees H L z a b).card) * hat H L f z a b (toSet T) := by
  have e : ∀ t : Endpoint.Pinning.Cube.Index H L univ z a b → Bool,
      Endpoint.Walsh.row T t * f (Endpoint.Pinning.Cube.orient t) =
        chi (toSet T) (toSet t) * f (flip z a b (toSet t)) /
          Real.sqrt (2 ^ (trees H L z a b).card) := by
    intro t
    rw [row_eq, orient_eq_flip]
    ring
  rw [sum_congr rfl fun t _ => e t, ← sum_div,
    sum_toSet (fun U => chi (toSet T) U * f (flip z a b U)), sum_chi_flip]
  have hN : (0 : ℝ) < 2 ^ (trees H L z a b).card := by positivity
  have hs := Real.mul_self_sqrt hN.le
  rw [div_eq_iff (Real.sqrt_pos.mpr hN).ne']
  linear_combination (-hat H L f z a b (toSet T)) * hs

end CubeTyped

/-! ### A single mode of the endpoint decomposition -/

section Modes

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (σ₀ : V → ℕ)

/-- The endpoint orientation cubes with live set `univ`. -/
abbrev cubes : Endpoint.Pinning.OrientationCubes H L univ σ₀ :=
  Endpoint.Palette.B H L univ σ₀

variable {H L σ₀}

theorem pinned_univ : Endpoint.Pinning.pinned H L univ σ₀ = Ω H L := by
  ext x
  simp [Endpoint.Pinning.pinned]

theorem lift_injective (j : (cubes H L σ₀).J) : Function.Injective ((cubes H L σ₀).lift j) :=
  fun _ _ h => orient_injective j (congrArg Subtype.val h)

theorem rows_lift (j : (cubes H L σ₀).J) (T : Endpoint.Walsh.Mask ((cubes H L σ₀).I j))
    (t : (cubes H L σ₀).I j → Bool) :
    Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩ ((cubes H L σ₀).lift j t) =
      Endpoint.Walsh.row T.val t := by
  change Endpoint.Walsh.extend ((cubes H L σ₀).lift j) T ((cubes H L σ₀).lift j t) = _
  unfold Endpoint.Walsh.extend
  rw [sum_filter, sum_eq_single t]
  · rw [if_pos rfl]
  · intro u _ hne
    rw [if_neg]
    intro h
    exact hne (lift_injective j h)
  · intro h
    exact absurd (mem_univ t) h

theorem rows_eq_zero (j : (cubes H L σ₀).J) (T : Endpoint.Walsh.Mask ((cubes H L σ₀).I j))
    {z : ↥(Endpoint.Pinning.pinned H L univ σ₀)} (h : ∀ t, (cubes H L σ₀).lift j t ≠ z) :
    Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩ z = 0 := by
  change Endpoint.Walsh.extend ((cubes H L σ₀).lift j) T z = 0
  unfold Endpoint.Walsh.extend
  exact sum_eq_zero fun t ht => absurd (mem_filter.mp ht).2 (h t)

theorem walshTrees_eq (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    Endpoint.Walsh.trees (cubes H L σ₀) k = toSet k.2.val := rfl

theorem toSet_mode_nonempty (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    (toSet k.2.val).Nonempty :=
  toSet_nonempty k.2.property

/-- The minimum mass of a mode is `mmin` of its marked trees. -/
theorem paletteMass_eq (w : V → ℝ) (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    Endpoint.Palette.mass H L univ σ₀ w k = mmin w (toSet k.2.val) := by
  unfold Endpoint.Palette.mass mmin
  rw [dif_pos (toSet_mode_nonempty k)]
  rfl

/-- The counting-measure coefficient of a mode is `√N` times the cube
coefficient relative to the catalog base point. -/
theorem coeff_eq (f : (V → ℕ) → ℝ) (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    Endpoint.Forest.coeff (Endpoint.Walsh.rows (cubes H L σ₀)) (fun z => f z.val) k =
      Real.sqrt (2 ^ (trees H L k.1.val.1 k.1.val.2.1 k.1.val.2.2).card) *
        hat H L f k.1.val.1 k.1.val.2.1 k.1.val.2.2 (toSet k.2.val) := by
  obtain ⟨j, T⟩ := k
  change Endpoint.Forest.coeff (Endpoint.Walsh.extend ((cubes H L σ₀).lift j))
    (fun z => f z.val) T = _
  rw [Endpoint.Walsh.coeff_extend]
  exact sum_row_mul (H := H) (L := L) T.val f

/-- The squares of a normalized row sum to one. -/
theorem sum_rows_sq (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    ∑ z, Endpoint.Walsh.rows (cubes H L σ₀) k z ^ 2 = 1 := by
  obtain ⟨j, T⟩ := k
  have h := Endpoint.Walsh.coeff_extend ((cubes H L σ₀).lift j)
    (Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩) T
  unfold Endpoint.Forest.coeff at h
  simp only [sq]
  change ∑ z, Endpoint.Walsh.extend ((cubes H L σ₀).lift j) T z *
    Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩ z = 1
  rw [h]
  simp only [rows_lift]
  rw [Endpoint.Walsh.orthogonal, if_pos rfl]

/-- The current of one mode at a state, in state coordinates: it vanishes
unless the state lies in the cube of the mode, and is then the quotient of
the Walsh coefficient relative to the state by the minimum mass. -/
theorem rows_mul_slow (w : V → ℝ) (f : (V → ℕ) → ℝ)
    (x : ↥(Endpoint.Pinning.pinned H L univ σ₀)) (k : Endpoint.Walsh.Mode (cubes H L σ₀)) :
    Endpoint.Walsh.rows (cubes H L σ₀) k x *
        Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
          (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val) k =
      if k.1.val.1 = Endpoint.Pinning.Cube.base H L univ x.val k.1.val.2.1 k.1.val.2.2 then
        hat H L f x.val k.1.val.2.1 k.1.val.2.2 (toSet k.2.val) / mmin w (toSet k.2.val)
      else 0 := by
  obtain ⟨j, T⟩ := k
  unfold Endpoint.Forest.slow
  rw [coeff_eq, paletteMass_eq]
  dsimp only
  have hab := (Endpoint.Pinning.Cube.spec j).2.1
  split_ifs with hc
  · obtain ⟨U, hU, hb⟩ := base_eq_flip (H := H) (L := L) x.val j.val.2.1 j.val.2.2
    have hz : j.val.1 = flip x.val j.val.2.1 j.val.2.2 U := hc.trans hb
    have htz : trees H L j.val.1 j.val.2.1 j.val.2.2 = trees H L x.val j.val.2.1 j.val.2.2 := by
      rw [hz, trees_flip hU]
    have hU' : U ⊆ trees H L j.val.1 j.val.2.1 j.val.2.2 := htz ▸ hU
    have hflip : flip j.val.1 j.val.2.1 j.val.2.2 U = x.val := by
      rw [hz, flip_flip hU hU, symmDiff_self, bot_eq_empty, flip_empty]
    have hlift : (cubes H L σ₀).lift j (ofSet U) = x :=
      Subtype.ext ((orient_eq_flip (ofSet U)).trans (by rw [toSet_ofSet hU', hflip]))
    have hrow : Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩ x =
        chi (toSet T.val) U / Real.sqrt (2 ^ (trees H L j.val.1 j.val.2.1 j.val.2.2).card) :=
      ((congrArg (Endpoint.Walsh.rows (cubes H L σ₀) ⟨j, T⟩) hlift).symm.trans
        (rows_lift j T (ofSet U))).trans (row_ofSet T.val hU')
    have hS : toSet T.val ⊆ trees H L j.val.1 j.val.2.1 j.val.2.2 := toSet_subset _
    rw [hrow, ← hflip, hat_flip f hU' hS]
    have hN : (0 : ℝ) < 2 ^ (trees H L j.val.1 j.val.2.1 j.val.2.2).card := by positivity
    have hs := (Real.sqrt_pos.mpr hN).ne'
    field_simp
  · rw [rows_eq_zero j T, zero_mul]
    intro t ht
    apply hc
    have hx : x.val = Endpoint.Pinning.Cube.orient t := by rw [← ht]; rfl
    rw [hx]
    exact ((Endpoint.Pinning.Cube.canonical t hab).trans (Endpoint.Pinning.Cube.spec j).2.2.2).symm

end Modes

end

end CubeCalc

end Potts
