import Proofs.EstRestore

/-!
# Est: deleting one vertex with a weighted repair (eq:vertex-delete, general `b`)

Proof of Lemma 11.3 (`count:weighted`) in `paper/v4/main.tex`: "Restore a blank at `r` using
the walk on `F[U]`, colorable by restriction.  The input can already have monochromatic edges in
`F`.  Each blocked site has `ℓ_i = d_{F[U]}(i)` and hence was tight in `F`.  The exchange creates
no new monochromatic edge of `F`, and all factors outside `F` incident to this site are one.
Blanking the donor can only increase the weight. … Each repair keeps at least a fraction `θ/2`
of the original weight.  By (eq:vertex-delete), removing a vertex increases the partition function
by a factor of at most `2n/θ`."

Generic form.  `E` carries the weights, the walks run on `F ⊆ E`.  Two hypotheses replace the
specific structure of §11:
* `hunit`: at a site `v` that can be blocked in `F[V]` (`ℓ_v ≤ d_{F[V]}(v)`), every edge of `E`
  outside `F` has factor one;
* `hfill`: an unblocked blank at `v` admits a missing color whose edges at `v` keep weight `≥ b`.

`pfOn_erase_le_weighted : b · Z(V - r) ≤ |V| · Z(V)`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable {n : ℕ}

/-- Moving a blocked blank along `F` does not decrease any factor of `E`. -/
theorem wtOff_swap_ge_two {E F : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} {Lst : Fin n → Finset ℕ}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w)
    (hunit : ∀ v ∈ V, (Lst v).card ≤ (nbV F V v).card →
      ∀ e ∈ onSet E V, e ∉ F → (e.1 = v ∨ e.2 = v) → ∀ a b, w e a b = 1)
    {z : Fin n → ℕ} {v u : Fin n} (hv : v ∈ V) (hblk : (Lst v).card ≤ (nbV F V v).card)
    (hinj : Set.InjOn z (nbV F V v)) (hu : u ∈ nbV F V v) :
    wtOff E V w z v ≤ wtOff E V w (fun i => z (Equiv.swap v u i)) u := by
  unfold wtOff
  apply Finset.prod_le_prod
  · intro e he
    exact ite_factor_nonneg hw he _ _ _
  · intro e he
    dsimp only
    have heE : e ∈ E := ((pf_mem_onSet E V e).mp he).1
    by_cases h' : e.1 ≠ u ∧ e.2 ≠ u
    · rw [if_pos h']
      by_cases hv' : e.1 ≠ v ∧ e.2 ≠ v
      · rw [if_pos hv', Equiv.swap_apply_of_ne_of_ne hv'.1 h'.1,
          Equiv.swap_apply_of_ne_of_ne hv'.2 h'.2]
      · rw [if_neg hv']
        apply le_of_eq
        symm
        have hor : e.1 = v ∨ e.2 = v := by tauto
        by_cases heF : e ∈ F
        · apply hw.off e he
          have heF' : e ∈ onSet F V := (pf_mem_onSet F V e).mpr
            ⟨heF, ((pf_mem_onSet E V e).mp he).2⟩
          rcases hor with h1 | h2
          · have h2v : e.2 ≠ v := fun h => hloop e heE (h1.trans h.symm)
            have hmem : e.2 ∈ nbV F V v := h1 ▸ snd_mem_nbV heF'
            rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2v h'.2]
            intro hzz
            exact h'.2 (hinj hu hmem hzz).symm
          · have h1v : e.1 ≠ v := fun h => hloop e heE (h.trans h2.symm)
            have hmem : e.1 ∈ nbV F V v := h2 ▸ fst_mem_nbV heF'
            rw [h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1v h'.1]
            intro hzz
            exact h'.1 (hinj hmem hu hzz)
        · exact hunit v hv hblk e he heF hor _ _
    · rw [if_neg h']
      exact ite_factor_le_one hw he _ _ _

/-- Along a walk on `F` whose proper prefixes are blocked, colors stay listed and the weight
of `E` off the blank does not decrease. -/
theorem walk_invariant_two {E F : EdgeSet n} {V : Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w)
    (hcard : ∀ v ∈ V, (nbV F V v).card ≤ (Lst v).card)
    (hunit : ∀ v ∈ V, (Lst v).card ≤ (nbV F V v).card →
      ∀ e ∈ onSet E V, e ∉ F → (e.1 = v ∨ e.2 = v) → ∀ a b, w e a b = 1)
    {r : Fin n} (hr : r ∈ V) {X : Fin n → ℕ} (hX : ListsOff Lst V X r) (l : List (Fin n)) :
    IsWalk (nbV F V) V r l →
      (∀ k < l.length, blockedAt (nbV F V) Lst (cfg X r (l.take k)) (wend r (l.take k))) →
        ListsOff Lst V (cfg X r l) (wend r l) ∧
          wtOff E V w X r ≤ wtOff E V w (cfg X r l) (wend r l) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    simpa using hX
  | append_singleton l u ih =>
    intro hwk hblk
    obtain ⟨hwl, _, hu⟩ := isWalk_append_single.mp hwk
    have hpre : ∀ k < l.length,
        blockedAt (nbV F V) Lst (cfg X r (l.take k)) (wend r (l.take k)) := by
      intro k hk
      have h := hblk k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length (le_of_lt hk)] at h
    obtain ⟨hL, hW⟩ := ih hwl hpre
    have hlast : blockedAt (nbV F V) Lst (cfg X r l) (wend r l) := by
      have h := hblk l.length (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at h
    have hvC : wend r l ∈ V := wend_mem hr hwl.1
    have hle : (Lst (wend r l)).card ≤ (nbV F V (wend r l)).card :=
      (Finset.card_le_card hlast).trans Finset.card_image_le
    obtain ⟨himg, hinj⟩ := (blocked_iff_bij (nbV F V) Lst _ _ (hcard _ hvC)).mp hlast
    rw [cfg_append_single, wend_append_single]
    exact ⟨listsOff_swap hL himg hu,
      hW.trans (wtOff_swap_ge_two hloop hw hunit hvC hle hinj hu)⟩

/-- Splitting a product into the edges at `v` and the rest. -/
theorem prod_split_at {E : EdgeSet n} {V : Finset (Fin n)} (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (z : Fin n → ℕ) (v : Fin n) (c : ℕ) :
    ∏ e ∈ onSet E V, w e (Function.update z v c e.1) (Function.update z v c e.2)
      = (∏ e ∈ onSet E V, if e.1 = v ∨ e.2 = v then
            w e (Function.update z v c e.1) (Function.update z v c e.2) else 1)
        * wtOff E V w z v := by
  unfold wtOff
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  by_cases h : e.1 = v ∨ e.2 = v
  · have h' : ¬ (e.1 ≠ v ∧ e.2 ≠ v) := by tauto
    rw [if_pos h, if_neg h', mul_one]
  · have h' : e.1 ≠ v ∧ e.2 ≠ v := by tauto
    rw [if_neg h, if_pos h', one_mul, Function.update_of_ne h'.1, Function.update_of_ne h'.2]

/-- **Equation (eq:vertex-delete) with a weighted repair: `b · Z(V - r) ≤ |V| · Z(V)`.** -/
theorem pfOn_erase_le_weighted {Lst : Fin n → Finset ℕ} {E F : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hFE : F ⊆ E)
    (hw : MonoWeight E V w)
    (hcard : ∀ v ∈ V, (nbV F V v).card ≤ (Lst v).card)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧ ∀ e ∈ onSet F V, y e.1 ≠ y e.2)
    (hunit : ∀ v ∈ V, (Lst v).card ≤ (nbV F V v).card →
      ∀ e ∈ onSet E V, e ∉ F → (e.1 = v ∨ e.2 = v) → ∀ a b, w e a b = 1)
    {b : ℚ} (hb : 0 ≤ b)
    (hfill : ∀ v ∈ V, ∀ z : Fin n → ℕ, (∃ c ∈ Lst v, c ∉ (nbV F V v).image z) →
      ∃ c ∈ Lst v, c ∉ (nbV F V v).image z ∧
        b ≤ ∏ e ∈ onSet E V, if e.1 = v ∨ e.2 = v then
              w e (Function.update z v c e.1) (Function.update z v c e.2) else 1)
    {r : Fin n} (hr : r ∈ V) :
    b * pfOn Lst E w (V.erase r) ≤ (V.card : ℚ) * pfOn Lst E w V := by
  have hloopF : ∀ e ∈ F, e.1 ≠ e.2 := fun e he => hloop e (hFE he)
  have hcol' : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧
      ∀ v ∈ V, ∀ j ∈ nbV F V v, y v ≠ y j := by
    obtain ⟨y, hyL, hyP⟩ := hcol
    refine ⟨y, hyL, fun v _ j hj => ?_⟩
    obtain ⟨hv, hjV, ha⟩ := mem_nbV.mp hj
    rcases ha with ha | ha
    · exact hyP (v, j) ((pf_mem_onSet F V _).mpr ⟨ha, hv, hjV⟩)
    · exact fun h => hyP (j, v) ((pf_mem_onSet F V _).mpr ⟨ha, hjV, hv⟩) h.symm
  obtain ⟨Fam, hFcard, hFw, hFs⟩ :=
    exists_walk_family (nbV_irrefl hloopF V) hcard (nbV_subset F V) hr hcol'
  choose l hlF hls using hFs
  have hwalk : ∀ X, IsWalk (nbV F V) V r (l X) := fun X => hFw _ (hlF X)
  have hvV : ∀ X, wend r (l X) ∈ V := fun X => wend_mem hr (hwalk X).1
  have hmiss : ∀ X, ∃ c ∈ Lst (wend r (l X)),
      c ∉ (nbV F V (wend r (l X))).image (cfg X r (l X)) := fun X =>
    Finset.not_subset.mp (hls X).2
  choose c hcL hcn hcb using fun X => hfill _ (hvV X) (cfg X r (l X)) (hmiss X)
  set A := Fintype.piFinset (fun i => if i ∈ V.erase r then Lst i else ({0} : Finset ℕ))
    with hA
  set B := Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)) with hB
  set y : (Fin n → ℕ) → (Fin n → ℕ) :=
    fun X => Function.update (cfg X r (l X)) (wend r (l X)) (c X) with hy
  set f : (Fin n → ℕ) → (Fin n → ℕ) × List (Fin n) := fun X => (y X, l X) with hf
  set wt : (Fin n → ℕ) → ℚ := fun z => ∏ e ∈ onSet E V, w e (z e.1) (z e.2) with hwt
  have hXmem : ∀ X ∈ A, ∀ i, X i ∈ (if i ∈ V.erase r then Lst i else ({0} : Finset ℕ)) :=
    fun X hX => Fintype.mem_piFinset.mp hX
  have hXr : ∀ X ∈ A, X r = 0 := by
    intro X hX
    have h := hXmem X hX r
    rw [if_neg (Finset.notMem_erase r V)] at h
    exact Finset.mem_singleton.mp h
  have hXout : ∀ X ∈ A, ∀ i, i ∉ V → X i = 0 := by
    intro X hX i hi
    have h := hXmem X hX i
    rw [if_neg (fun h' => hi (Finset.mem_of_mem_erase h'))] at h
    exact Finset.mem_singleton.mp h
  have hXL : ∀ X ∈ A, ListsOff Lst V X r := by
    intro X hX i hi hir
    have h := hXmem X hX i
    rwa [if_pos (Finset.mem_erase.mpr ⟨hir, hi⟩)] at h
  have hinv : ∀ X ∈ A, ListsOff Lst V (cfg X r (l X)) (wend r (l X)) ∧
      wtOff E V w X r ≤ wtOff E V w (cfg X r (l X)) (wend r (l X)) := fun X hX =>
    walk_invariant_two hloop hw hcard hunit hr (hXL X hX) (l X) (hwalk X) (hls X).1
  have hyB : ∀ X ∈ A, y X ∈ B := by
    intro X hX
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    by_cases hi : i ∈ V
    · rw [if_pos hi]
      by_cases hiv : i = wend r (l X)
      · rw [hy]
        dsimp only
        rw [hiv, Function.update_self]
        exact hcL X
      · rw [hy]
        dsimp only
        rw [Function.update_of_ne hiv]
        exact (hinv X hX).1 i hi hiv
    · rw [if_neg hi]
      have hiv : i ≠ wend r (l X) := fun h => hi (h ▸ hvV X)
      rw [hy]
      dsimp only
      rw [Function.update_of_ne hiv]
      simp only [cfg]
      rw [wpermAux_apply_of_notMem hr (hwalk X).1 hi, hXout X hX i hi]
      exact Finset.mem_singleton_self 0
  have hywt : ∀ X ∈ A, b * ∏ e ∈ onSet E (V.erase r), w e (X e.1) (X e.2) ≤ wt (y X) := by
    intro X hX
    rw [← wtOff_eq_erase]
    have hoff0 : 0 ≤ wtOff E V w (cfg X r (l X)) (wend r (l X)) :=
      Finset.prod_nonneg (fun e he => ite_factor_nonneg hw he _ _ _)
    have hsplit := prod_split_at (E := E) (V := V) w (cfg X r (l X)) (wend r (l X)) (c X)
    calc b * wtOff E V w X r ≤ b * wtOff E V w (cfg X r (l X)) (wend r (l X)) :=
          mul_le_mul_of_nonneg_left (hinv X hX).2 hb
      _ ≤ (∏ e ∈ onSet E V, if e.1 = wend r (l X) ∨ e.2 = wend r (l X) then
              w e (Function.update (cfg X r (l X)) (wend r (l X)) (c X) e.1)
                (Function.update (cfg X r (l X)) (wend r (l X)) (c X) e.2) else 1)
            * wtOff E V w (cfg X r (l X)) (wend r (l X)) :=
          mul_le_mul_of_nonneg_right (hcb X) hoff0
      _ = wt (y X) := hsplit.symm
  have hinj : Set.InjOn f ↑A := by
    intro X hX X' hX' hXX
    have hyy : y X = y X' := congrArg Prod.fst hXX
    have hll : l X = l X' := congrArg Prod.snd hXX
    have hcfg : cfg X r (l X) = cfg X' r (l X) := by
      funext i
      by_cases hiv : i = wend r (l X)
      · rw [hiv, cfg_wend, cfg_wend, hXr X hX, hXr X' hX']
      · have h1 : y X i = cfg X r (l X) i := by
          rw [hy]
          exact Function.update_of_ne hiv _ _
        have h2 : y X' i = cfg X' r (l X) i := by
          rw [hy]
          dsimp only
          rw [← hll]
          exact Function.update_of_ne hiv _ _
        rw [← h1, ← h2, hyy]
    exact eq_of_cfg_eq hcfg
  have hwt0 : ∀ z, 0 ≤ wt z := fun z =>
    Finset.prod_nonneg (fun e he => hw.nonneg e he _ _)
  have himg : A.image f ⊆ B ×ˢ Fam := by
    intro p hp
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hyB X hX, hlF X⟩
  calc b * pfOn Lst E w (V.erase r)
      = ∑ X ∈ A, b * ∏ e ∈ onSet E (V.erase r), w e (X e.1) (X e.2) := by
        rw [pfOn_eq_sum_wtV, Finset.mul_sum]
        rfl
    _ ≤ ∑ X ∈ A, wt (y X) := Finset.sum_le_sum hywt
    _ = ∑ p ∈ A.image f, wt p.1 :=
        (Finset.sum_image (f := fun p : (Fin n → ℕ) × List (Fin n) => wt p.1) hinj).symm
    _ ≤ ∑ p ∈ B ×ˢ Fam, wt p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => hwt0 p.1)
    _ = (Fam.card : ℚ) * ∑ z ∈ B, wt z := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Fam.card : ℚ) * pfOn Lst E w V := rfl
    _ ≤ (V.card : ℚ) * pfOn Lst E w V :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (pfOn_nonneg hw)

end Forest.Est
