import Proofs.EstRepair
import Proofs.EstSplit

/-!
# Est: deleting one vertex (equation `eq:vertex-delete` with `b = 1`)

Paragraph "Deleting one vertex" after Lemma 10.1 in `paper/v4/main.tex`.  Give the edges of
the graph induced by `E` on `V` arbitrary factors in `[0,1]` on monochromatic edges (factor `1`
otherwise), and assume a proper list coloring of `V` when all edges are hard, with
`d_v ≤ ℓ_v` on `V`.  Erase a vertex `r` and use a successful walk from the family of
Lemma 10.1 to restore it.  No new monochromatic edge is created, so the weight cannot decrease,
and the input is recovered from the output and the walk index.  Hence

`pfOn_erase_le : Z(V - r) ≤ |V| · Z(V)`.

The weight comparison is done factor by factor (`wtOff_swap_ge`, `wtOff_le_fill`): along the
walk every factor of an edge avoiding the blank can only increase.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable {n : ℕ}

/-! ## The induced neighbourhood -/

/-- Neighbours of `i` in the graph induced by `E` on `V` (empty off `V`). -/
def nbV (E : EdgeSet n) (V : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if i ∈ V then V.filter (adjacent E i) else ∅

theorem mem_nbV {E : EdgeSet n} {V : Finset (Fin n)} {i j : Fin n} :
    j ∈ nbV E V i ↔ i ∈ V ∧ j ∈ V ∧ adjacent E i j := by
  unfold nbV
  split_ifs with h
  · simp only [Finset.mem_filter, h, true_and]
  · simp only [Finset.notMem_empty, h, false_and]

theorem nbV_symm (E : EdgeSet n) (V : Finset (Fin n)) :
    ∀ i j, j ∈ nbV E V i → i ∈ nbV E V j := by
  intro i j h
  obtain ⟨hi, hj, ha⟩ := mem_nbV.mp h
  exact mem_nbV.mpr ⟨hj, hi, ha.symm⟩

theorem nbV_irrefl {E : EdgeSet n} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (V : Finset (Fin n)) :
    ∀ i, i ∉ nbV E V i := by
  intro i h
  obtain ⟨_, _, ha⟩ := mem_nbV.mp h
  rcases ha with ha | ha
  · exact hloop _ ha rfl
  · exact hloop _ ha rfl

theorem nbV_subset (E : EdgeSet n) (V : Finset (Fin n)) : ∀ v ∈ V, nbV E V v ⊆ V :=
  fun _ _ _ hj => (mem_nbV.mp hj).2.1

theorem snd_mem_nbV {E : EdgeSet n} {V : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ onSet E V) : e.2 ∈ nbV E V e.1 := by
  obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet E V e).mp he
  exact mem_nbV.mpr ⟨h1, h2, Or.inl heE⟩

theorem fst_mem_nbV {E : EdgeSet n} {V : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ onSet E V) : e.1 ∈ nbV E V e.2 :=
  nbV_symm E V _ _ (snd_mem_nbV he)

/-! ## Weights that penalise only monochromatic edges -/

/-- Edge weights in `[0,1]`, equal to `1` on bichromatic edges. -/
structure MonoWeight (E : EdgeSet n) (V : Finset (Fin n)) (w : Fin n × Fin n → ℕ → ℕ → ℚ) :
    Prop where
  nonneg : ∀ e ∈ onSet E V, ∀ a b, 0 ≤ w e a b
  le_one : ∀ e ∈ onSet E V, ∀ a b, w e a b ≤ 1
  off : ∀ e ∈ onSet E V, ∀ a b, a ≠ b → w e a b = 1

/-- The weight of `z` on `V`, ignoring the edges at the blank `b`. -/
def wtOff (E : EdgeSet n) (V : Finset (Fin n)) (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (z : Fin n → ℕ) (b : Fin n) : ℚ :=
  ∏ e ∈ onSet E V, if e.1 ≠ b ∧ e.2 ≠ b then w e (z e.1) (z e.2) else 1

theorem wtOff_eq_erase (E : EdgeSet n) (V : Finset (Fin n)) (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (z : Fin n → ℕ) (b : Fin n) :
    wtOff E V w z b = ∏ e ∈ onSet E (V.erase b), w e (z e.1) (z e.2) := by
  unfold wtOff
  have hset : onSet E (V.erase b) = (onSet E V).filter (fun e => e.1 ≠ b ∧ e.2 ≠ b) := by
    ext e
    rw [pf_mem_onSet, Finset.mem_filter, pf_mem_onSet, Finset.mem_erase, Finset.mem_erase]
    tauto
  rw [hset, Finset.prod_filter]

theorem ite_factor_nonneg {E : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hw : MonoWeight E V w) {e : Fin n × Fin n}
    (he : e ∈ onSet E V) (p : Prop) [Decidable p] (a b : ℕ) :
    0 ≤ (if p then w e a b else 1) := by
  split_ifs
  · exact hw.nonneg e he a b
  · exact zero_le_one

theorem ite_factor_le_one {E : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hw : MonoWeight E V w) {e : Fin n × Fin n}
    (he : e ∈ onSet E V) (p : Prop) [Decidable p] (a b : ℕ) :
    (if p then w e a b else 1) ≤ 1 := by
  split_ifs
  · exact hw.le_one e he a b
  · exact le_rfl

/-- Moving a blocked blank to a neighbour does not decrease any factor. -/
theorem wtOff_swap_ge {E : EdgeSet n} {V : Finset (Fin n)} {w : Fin n × Fin n → ℕ → ℕ → ℚ}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w) {z : Fin n → ℕ} {v u : Fin n}
    (hinj : Set.InjOn z (nbV E V v)) (hu : u ∈ nbV E V v) :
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
      by_cases hv : e.1 ≠ v ∧ e.2 ≠ v
      · rw [if_pos hv, Equiv.swap_apply_of_ne_of_ne hv.1 h'.1,
          Equiv.swap_apply_of_ne_of_ne hv.2 h'.2]
      · rw [if_neg hv]
        apply le_of_eq
        symm
        apply hw.off e he
        have hor : e.1 = v ∨ e.2 = v := by tauto
        rcases hor with h1 | h2
        · have h2v : e.2 ≠ v := fun h => hloop e heE (h1.trans h.symm)
          have hmem : e.2 ∈ nbV E V v := h1 ▸ snd_mem_nbV he
          rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2v h'.2]
          intro hzz
          exact h'.2 (hinj hu hmem hzz).symm
        · have h1v : e.1 ≠ v := fun h => hloop e heE (h.trans h2.symm)
          have hmem : e.1 ∈ nbV E V v := h2 ▸ fst_mem_nbV he
          rw [h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1v h'.1]
          intro hzz
          exact h'.1 (hinj hmem hu hzz)
    · rw [if_neg h']
      exact ite_factor_le_one hw he _ _ _

/-- Filling an unblocked blank with a missing color does not decrease any factor. -/
theorem wtOff_le_fill {E : EdgeSet n} {V : Finset (Fin n)} {w : Fin n × Fin n → ℕ → ℕ → ℚ}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w) {z : Fin n → ℕ} {v : Fin n} {c : ℕ}
    (hcn : c ∉ (nbV E V v).image z) :
    wtOff E V w z v
      ≤ ∏ e ∈ onSet E V, w e (Function.update z v c e.1) (Function.update z v c e.2) := by
  unfold wtOff
  apply Finset.prod_le_prod
  · intro e he
    exact ite_factor_nonneg hw he _ _ _
  · intro e he
    have heE : e ∈ E := ((pf_mem_onSet E V e).mp he).1
    by_cases hv : e.1 ≠ v ∧ e.2 ≠ v
    · rw [if_pos hv, Function.update_of_ne hv.1, Function.update_of_ne hv.2]
    · rw [if_neg hv]
      apply le_of_eq
      symm
      apply hw.off e he
      have hor : e.1 = v ∨ e.2 = v := by tauto
      rcases hor with h1 | h2
      · have h2v : e.2 ≠ v := fun h => hloop e heE (h1.trans h.symm)
        have hmem : e.2 ∈ nbV E V v := h1 ▸ snd_mem_nbV he
        rw [h1, Function.update_self, Function.update_of_ne h2v]
        intro hc
        exact hcn (hc ▸ Finset.mem_image_of_mem z hmem)
      · have h1v : e.1 ≠ v := fun h => hloop e heE (h.trans h2.symm)
        have hmem : e.1 ∈ nbV E V v := h2 ▸ fst_mem_nbV he
        rw [h2, Function.update_self, Function.update_of_ne h1v]
        intro hc
        exact hcn (hc.symm ▸ Finset.mem_image_of_mem z hmem)

/-! ## Lists along the walk -/

/-- Every non-blank site of `V` carries a color of its own list. -/
def ListsOff (Lst : Fin n → Finset ℕ) (V : Finset (Fin n)) (z : Fin n → ℕ) (b : Fin n) : Prop :=
  ∀ i ∈ V, i ≠ b → z i ∈ Lst i

theorem listsOff_swap {E : EdgeSet n} {V : Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {z : Fin n → ℕ} {v u : Fin n} (hP : ListsOff Lst V z v)
    (himg : (nbV E V v).image z = Lst v) (hu : u ∈ nbV E V v) :
    ListsOff Lst V (fun i => z (Equiv.swap v u i)) u := by
  intro i hi hiu
  dsimp only
  by_cases hiv : i = v
  · rw [hiv, Equiv.swap_apply_left, ← himg]
    exact Finset.mem_image_of_mem z hu
  · rw [Equiv.swap_apply_of_ne_of_ne hiv hiu]
    exact hP i hi hiv

/-- **Along a walk whose proper prefixes are blocked, colors stay listed and the weight off
the blank does not decrease.** -/
theorem walk_invariant {E : EdgeSet n} {V : Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w)
    (hcard : ∀ v ∈ V, (nbV E V v).card ≤ (Lst v).card) {r : Fin n} (hr : r ∈ V)
    {X : Fin n → ℕ} (hX : ListsOff Lst V X r) (l : List (Fin n)) :
    IsWalk (nbV E V) V r l →
      (∀ k < l.length, blockedAt (nbV E V) Lst (cfg X r (l.take k)) (wend r (l.take k))) →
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
        blockedAt (nbV E V) Lst (cfg X r (l.take k)) (wend r (l.take k)) := by
      intro k hk
      have h := hblk k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length (le_of_lt hk)] at h
    obtain ⟨hL, hW⟩ := ih hwl hpre
    have hlast : blockedAt (nbV E V) Lst (cfg X r l) (wend r l) := by
      have h := hblk l.length (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at h
    have hvC : wend r l ∈ V := wend_mem hr hwl.1
    obtain ⟨himg, hinj⟩ := (blocked_iff_bij (nbV E V) Lst _ _ (hcard _ hvC)).mp hlast
    rw [cfg_append_single, wend_append_single]
    exact ⟨listsOff_swap hL himg hu, hW.trans (wtOff_swap_ge hloop hw hinj hu)⟩

/-! ## Deleting one vertex -/

theorem pfOn_nonneg {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hw : MonoWeight E V w) : 0 ≤ pfOn Lst E w V :=
  Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun e he => hw.nonneg e he _ _))

theorem monoWeight_mono {E : EdgeSet n} {V V' : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hw : MonoWeight E V w) (hVV : V' ⊆ V) :
    MonoWeight E V' w := by
  have hsub : ∀ e ∈ onSet E V', e ∈ onSet E V := fun e he => by
    obtain ⟨h0, h1, h2⟩ := (pf_mem_onSet E V' e).mp he
    exact (pf_mem_onSet E V e).mpr ⟨h0, hVV h1, hVV h2⟩
  exact ⟨fun e he => hw.nonneg e (hsub e he), fun e he => hw.le_one e (hsub e he),
    fun e he => hw.off e (hsub e he)⟩

/-- **Equation `eq:vertex-delete` with `b = 1`:** `Z(V - r) ≤ |V| · Z(V)`. -/
theorem pfOn_erase_le {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {w : Fin n × Fin n → ℕ → ℕ → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hw : MonoWeight E V w)
    (hcard : ∀ v ∈ V, (nbV E V v).card ≤ (Lst v).card)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧ ∀ e ∈ onSet E V, y e.1 ≠ y e.2)
    {r : Fin n} (hr : r ∈ V) :
    pfOn Lst E w (V.erase r) ≤ (V.card : ℚ) * pfOn Lst E w V := by
  have hcol' : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧
      ∀ v ∈ V, ∀ j ∈ nbV E V v, y v ≠ y j := by
    obtain ⟨y, hyL, hyP⟩ := hcol
    refine ⟨y, hyL, fun v _ j hj => ?_⟩
    obtain ⟨hv, hjV, ha⟩ := mem_nbV.mp hj
    rcases ha with ha | ha
    · exact hyP (v, j) ((pf_mem_onSet E V _).mpr ⟨ha, hv, hjV⟩)
    · exact fun h => hyP (j, v) ((pf_mem_onSet E V _).mpr ⟨ha, hjV, hv⟩) h.symm
  obtain ⟨F, hFcard, hFw, hFs⟩ :=
    exists_walk_family (nbV_irrefl hloop V) hcard (nbV_subset E V) hr hcol'
  choose l hlF hls using hFs
  choose c hcL hcn using fun X => Finset.not_subset.mp (hls X).2
  set A := Fintype.piFinset (fun i => if i ∈ V.erase r then Lst i else ({0} : Finset ℕ))
    with hA
  set B := Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)) with hB
  set y : (Fin n → ℕ) → (Fin n → ℕ) :=
    fun X => Function.update (cfg X r (l X)) (wend r (l X)) (c X) with hy
  set f : (Fin n → ℕ) → (Fin n → ℕ) × List (Fin n) := fun X => (y X, l X) with hf
  set wt : (Fin n → ℕ) → ℚ := fun z => ∏ e ∈ onSet E V, w e (z e.1) (z e.2) with hwt
  -- facts about inputs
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
  have hwalk : ∀ X, IsWalk (nbV E V) V r (l X) := fun X => hFw _ (hlF X)
  have hinv : ∀ X ∈ A, ListsOff Lst V (cfg X r (l X)) (wend r (l X)) ∧
      wtOff E V w X r ≤ wtOff E V w (cfg X r (l X)) (wend r (l X)) := fun X hX =>
    walk_invariant hloop hw hcard hr (hXL X hX) (l X) (hwalk X) (hls X).1
  have hvV : ∀ X, wend r (l X) ∈ V := fun X => wend_mem hr (hwalk X).1
  -- outputs are listed assignments of `V`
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
  -- weights do not decrease
  have hywt : ∀ X ∈ A, ∏ e ∈ onSet E (V.erase r), w e (X e.1) (X e.2) ≤ wt (y X) := by
    intro X hX
    rw [← wtOff_eq_erase]
    exact (hinv X hX).2.trans (wtOff_le_fill hloop hw (hcn X))
  -- the input is recovered from the output and the walk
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
  -- summation
  have hwt0 : ∀ z, 0 ≤ wt z := fun z =>
    Finset.prod_nonneg (fun e he => hw.nonneg e he _ _)
  have himg : A.image f ⊆ B ×ˢ F := by
    intro p hp
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hyB X hX, hlF X⟩
  calc pfOn Lst E w (V.erase r)
      = ∑ X ∈ A, ∏ e ∈ onSet E (V.erase r), w e (X e.1) (X e.2) := rfl
    _ ≤ ∑ X ∈ A, wt (y X) := Finset.sum_le_sum hywt
    _ = ∑ p ∈ A.image f, wt p.1 :=
        (Finset.sum_image (f := fun p : (Fin n → ℕ) × List (Fin n) => wt p.1) hinj).symm
    _ ≤ ∑ p ∈ B ×ˢ F, wt p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => hwt0 p.1)
    _ = (F.card : ℚ) * ∑ z ∈ B, wt z := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (F.card : ℚ) * pfOn Lst E w V := rfl
    _ ≤ (V.card : ℚ) * pfOn Lst E w V :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (pfOn_nonneg hw)

end Forest.Est
