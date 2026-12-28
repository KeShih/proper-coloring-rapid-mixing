import Proofs.EstRepair
import Proofs.EstTight

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest.Estimator

/-!
# Est: the row spans by prepending, and the decision criterion (Corollary `count:family`)

Section `sec:repair` of `paper/v4/main.tex`.

* `rowOf_cons`, `evalX_swapRow`: prepending an edge `v → v₁` to a walk from `v₁` exchanges the
  token columns `v` and `v₁` of its augmented row and leaves the right side fixed
  ("Choosing the walks").
* `rowSpan`: the span of the rows of all walks from `v` inside `C` with at most `ℓ` steps;
  `rowSpan_zero`, `rowSpan_succ`: it is computed by prepending each edge at `v` to the walks of
  the next shorter length, so the row spans of all starts are obtained together in increasing
  length.
* `colorable_iff_eval`: for an assignment `X` that is a proper list coloring of `C` off the
  blank `r`, the component is colorable iff some vector of `rowSpan … r (|C| - 1)` does not
  vanish on `X` (Corollary `count:family`: a success gives a full coloring, and the lemma
  guarantees success whenever one exists).
* `failed_iff_eval`: the same for a hard component of a `Setup`: it is failed iff the whole row
  span vanishes on a one-blank coloring.
-/

/-! ## Column transposition and the cons rule -/

/-- Exchange the token columns `a` and `b` of an augmented row; the right side is fixed. -/
def swapRow {n : ℕ} (a b : Fin n) : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ) where
  toFun p := (fun i => p.1 (Equiv.swap a b i), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem de_swapRow_apply {n : ℕ} (a b : Fin n) (p : (Fin n → ℚ) × ℚ) :
    swapRow a b p = (fun i => p.1 (Equiv.swap a b i), p.2) := rfl

/-- **Prepending an edge exchanges two token columns.** -/
theorem rowOf_cons {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (v v₁ : Fin n) (w : List (Fin n)) :
    rowOf nb Lst v (v₁ :: w) = swapRow v v₁ (rowOf nb Lst v₁ w) := by
  rw [de_swapRow_apply]
  refine Prod.ext ?_ rfl
  funext i
  have hiff : i ∈ (nb (wend v (v₁ :: w))).image (wpermAux v (v₁ :: w)) ↔
      Equiv.swap v v₁ i ∈ (nb (wend v₁ w)).image (wpermAux v₁ w) := by
    rw [wend_cons, wpermAux_cons]
    simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨j, hj, hji⟩
      refine ⟨j, hj, ?_⟩
      rw [← hji, Equiv.swap_apply_self]
    · rintro ⟨j, hj, hji⟩
      refine ⟨j, hj, ?_⟩
      rw [hji, Equiv.swap_apply_self]
  exact if_congr hiff rfl rfl

/-- Exchanging two columns of a row is exchanging the two tokens. -/
theorem evalX_swapRow {n : ℕ} (X : Fin n → ℕ) (a b : Fin n) (p : (Fin n → ℚ) × ℚ) :
    evalX X (swapRow a b p) = evalX (fun i => X (Equiv.swap a b i)) p := by
  rw [evalX_apply, evalX_apply, de_swapRow_apply]
  dsimp only
  congr 1
  rw [← Equiv.sum_comp (Equiv.swap a b) (fun i => p.1 i * (2 : ℚ) ^ X (Equiv.swap a b i))]
  simp only [Equiv.swap_apply_self]

/-! ## Walks of the next length -/

theorem de_isWalk_cons_iff {n : ℕ} {nb : Fin n → Finset (Fin n)} {C : Finset (Fin n)}
    {v v₁ : Fin n} {w : List (Fin n)} :
    IsWalk nb C v (v₁ :: w) ↔ (v₁ ∈ nb v ∧ v₁ ∈ C) ∧ IsWalk nb C v₁ w := by
  unfold IsWalk
  rw [List.isChain_cons_cons]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

/-- A walk of at most `ℓ + 1` steps from `v` is trivial or starts with an edge `v → v₁` into
`C` followed by a walk of at most `ℓ` steps from `v₁`. -/
theorem mem_walksFrom_succ {n : ℕ} {nb : Fin n → Finset (Fin n)} {C : Finset (Fin n)}
    {v : Fin n} {ℓ : ℕ} {l : List (Fin n)} :
    l ∈ walksFrom nb C v (ℓ + 1) ↔
      l = [] ∨ ∃ v₁ ∈ (nb v).filter (· ∈ C), ∃ w ∈ walksFrom nb C v₁ ℓ, l = v₁ :: w := by
  rw [mem_walksFrom]
  constructor
  · rintro ⟨hlen, hw⟩
    cases l with
    | nil => exact Or.inl rfl
    | cons v₁ w =>
      right
      obtain ⟨⟨h1, h2⟩, hw'⟩ := de_isWalk_cons_iff.mp hw
      refine ⟨v₁, Finset.mem_filter.mpr ⟨h1, h2⟩, w, mem_walksFrom.mpr ⟨?_, hw'⟩, rfl⟩
      rw [List.length_cons] at hlen
      omega
  · rintro (rfl | ⟨v₁, hv₁, w, hw, rfl⟩)
    · exact ⟨Nat.zero_le _, isWalk_nil nb C v⟩
    · obtain ⟨hlen, hw'⟩ := mem_walksFrom.mp hw
      refine ⟨by rw [List.length_cons]; omega, ?_⟩
      exact de_isWalk_cons_iff.mpr ⟨Finset.mem_filter.mp hv₁, hw'⟩

theorem walksFrom_succ {n : ℕ} (nb : Fin n → Finset (Fin n)) (C : Finset (Fin n)) (v : Fin n)
    (ℓ : ℕ) : walksFrom nb C v (ℓ + 1) =
      insert [] (((nb v).filter (· ∈ C)).biUnion
        (fun v₁ => (walksFrom nb C v₁ ℓ).image (v₁ :: ·))) := by
  ext l
  rw [mem_walksFrom_succ, Finset.mem_insert, Finset.mem_biUnion]
  simp only [Finset.mem_image]
  constructor
  · rintro (h | ⟨v₁, hv₁, w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v₁, hv₁, w, hw, rfl⟩
  · rintro (h | ⟨v₁, hv₁, w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v₁, hv₁, w, hw, rfl⟩

theorem de_walksFrom_zero {n : ℕ} (nb : Fin n → Finset (Fin n)) (C : Finset (Fin n))
    (v : Fin n) : walksFrom nb C v 0 = {[]} := by
  ext l
  rw [mem_walksFrom, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, -⟩
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  · rintro rfl
    exact ⟨le_rfl, isWalk_nil nb C v⟩

/-! ## The row spans -/

/-- The span of the augmented rows of all walks from `v` inside `C` with at most `ℓ` steps. -/
def rowSpan {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (v : Fin n) (ℓ : ℕ) : Submodule ℚ ((Fin n → ℚ) × ℚ) :=
  Submodule.span ℚ
    (((walksFrom nb C v ℓ).image (rowOf nb Lst v) : Finset _) : Set ((Fin n → ℚ) × ℚ))

theorem de_rowOf_mem_rowSpan {n : ℕ} {nb : Fin n → Finset (Fin n)} (Lst : Fin n → Finset ℕ)
    {C : Finset (Fin n)} {v : Fin n} {ℓ : ℕ} {l : List (Fin n)}
    (hl : l ∈ walksFrom nb C v ℓ) : rowOf nb Lst v l ∈ rowSpan nb Lst C v ℓ :=
  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl))

/-- A subspace contains the row span iff it contains the rows of the walks. -/
theorem de_rowSpan_le_iff {n : ℕ} {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} {v : Fin n} {ℓ : ℕ} {P : Submodule ℚ ((Fin n → ℚ) × ℚ)} :
    rowSpan nb Lst C v ℓ ≤ P ↔ ∀ l ∈ walksFrom nb C v ℓ, rowOf nb Lst v l ∈ P := by
  unfold rowSpan
  rw [Submodule.span_le]
  constructor
  · intro h l hl
    exact h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl))
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact h l hl

theorem rowSpan_zero {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (v : Fin n) :
    rowSpan nb Lst C v 0 = Submodule.span ℚ {rowOf nb Lst v []} := by
  unfold rowSpan
  rw [de_walksFrom_zero, Finset.image_singleton, Finset.coe_singleton]

/-- **The row spans by prepending.** The rows of walks of at most `ℓ + 1` steps from `v` are
spanned by the trivial row and by the rows of walks of at most `ℓ` steps from the neighbours
`v₁ ∈ C` of `v`, with the columns `v` and `v₁` exchanged. -/
theorem rowSpan_succ {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (v : Fin n) (ℓ : ℕ) :
    rowSpan nb Lst C v (ℓ + 1) = Submodule.span ℚ {rowOf nb Lst v []} ⊔
      ⨆ v₁ ∈ (nb v).filter (· ∈ C), (rowSpan nb Lst C v₁ ℓ).map (swapRow v v₁) := by
  apply le_antisymm
  · rw [de_rowSpan_le_iff]
    intro l hl
    rcases mem_walksFrom_succ.mp hl with rfl | ⟨v₁, hv₁, w, hw, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · refine Submodule.mem_sup_right ?_
      have hmem : rowOf nb Lst v (v₁ :: w) ∈ (rowSpan nb Lst C v₁ ℓ).map (swapRow v v₁) := by
        rw [rowOf_cons]
        exact Submodule.mem_map_of_mem (de_rowOf_mem_rowSpan Lst hw)
      have hle : (rowSpan nb Lst C v₁ ℓ).map (swapRow v v₁) ≤
          ⨆ v₂ ∈ (nb v).filter (· ∈ C), (rowSpan nb Lst C v₂ ℓ).map (swapRow v v₂) :=
        le_iSup₂_of_le (f := fun v₂ (_ : v₂ ∈ (nb v).filter (· ∈ C)) =>
          (rowSpan nb Lst C v₂ ℓ).map (swapRow v v₂)) v₁ hv₁ le_rfl
      exact hle hmem
  · refine sup_le ?_ (iSup₂_le fun v₁ hv₁ => ?_)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact de_rowOf_mem_rowSpan Lst (mem_walksFrom_succ.mpr (Or.inl rfl))
    · rw [Submodule.map_le_iff_le_comap, de_rowSpan_le_iff]
      intro w hw
      rw [Submodule.mem_comap, ← rowOf_cons]
      exact de_rowOf_mem_rowSpan Lst (mem_walksFrom_succ.mpr (Or.inr ⟨v₁, hv₁, w, hw, rfl⟩))

/-! ## The decision criterion -/

/-- **Corollary `count:family`, decision.** Let `X` be a proper list coloring of `C` off the
blank `r`.  Then `C` has a proper list coloring iff some vector of the row span of the walks
from `r` with fewer than `|C|` steps does not vanish on `X`.  A shortest walk with a
nonvanishing row succeeds, and its fill is a proper coloring. -/
theorem colorable_iff_eval {n : ℕ} {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    (hcard : ∀ v ∈ C, (nb v).card ≤ (Lst v).card) (hclos : ∀ v ∈ C, nb v ⊆ C)
    {r : Fin n} (hr : r ∈ C) {X : Fin n → ℕ} (hX : OffProper nb Lst C X r) :
    (∃ y : Fin n → ℕ, (∀ v ∈ C, y v ∈ Lst v) ∧ ∀ v ∈ C, ∀ j ∈ nb v, y v ≠ y j) ↔
      ∃ b ∈ rowSpan nb Lst C r (C.card - 1), evalX X b ≠ 0 := by
  -- the parity test of a walk in `C` is `evalX X (rowOf …) = 0`
  have htest : ∀ l, IsWalk nb C r l →
      (evalX X (rowOf nb Lst r l) = 0 ↔ blockedAt nb Lst (cfg X r l) (wend r l)) :=
    fun l hl => evalX_rowOf_eq_zero_iff nb Lst X r l (hcard _ (wend_mem hr hl.1))
  constructor
  · rintro ⟨y, hyL, hyP⟩
    obtain ⟨l, hlen, hw, hs⟩ := exists_success hirr hclos hr hyL hyP X
    refine ⟨rowOf nb Lst r l, de_rowOf_mem_rowSpan Lst (mem_walksFrom.mpr ⟨?_, hw⟩), ?_⟩
    · omega
    · exact fun h => hs.2 ((htest l hw).mp h)
  · rintro ⟨b, hb, hbX⟩
    set S := walksFrom nb C r (C.card - 1) with hS
    -- some generator does not vanish
    have hex : ∃ l ∈ S, evalX X (rowOf nb Lst r l) ≠ 0 := by
      by_contra hcon
      apply hbX
      refine eval_eq_zero_of_mem_span (evalX X) ?_ hb
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      by_contra hne
      exact hcon ⟨l, hl, hne⟩
    obtain ⟨l1, hl1S, hl1⟩ := hex
    set G := S.filter (fun l => evalX X (rowOf nb Lst r l) ≠ 0) with hG
    have hGne : G.Nonempty := ⟨l1, Finset.mem_filter.mpr ⟨hl1S, hl1⟩⟩
    -- a shortest walk with a nonvanishing row
    obtain ⟨l0, hl0G, hmin⟩ := Finset.exists_min_image G List.length hGne
    have hl0S : l0 ∈ S := (Finset.mem_filter.mp hl0G).1
    have hl0f : evalX X (rowOf nb Lst r l0) ≠ 0 := (Finset.mem_filter.mp hl0G).2
    have hw0 : IsWalk nb C r l0 := (mem_walksFrom.mp hl0S).2
    have hsucc : success nb Lst X r l0 := by
      refine ⟨fun k hk => ?_, fun h => hl0f ((htest l0 hw0).mpr h)⟩
      have hwp : IsWalk nb C r (l0.take k) := isWalk_take hw0 k
      have hplen : (l0.take k).length = k := by
        rw [List.length_take]
        exact min_eq_left (le_of_lt hk)
      have hpS : l0.take k ∈ S := by
        refine mem_walksFrom.mpr ⟨?_, hwp⟩
        have := (mem_walksFrom.mp hl0S).1
        omega
      apply (htest _ hwp).mp
      by_contra hpf
      have hpG : l0.take k ∈ G := Finset.mem_filter.mpr ⟨hpS, hpf⟩
      have := hmin _ hpG
      omega
    obtain ⟨c, -, -, hyL, hyP⟩ := success_fill hsym hirr hcard hr hX hw0 hsucc
    exact ⟨Function.update (cfg X r l0) (wend r l0) c, hyL, hyP⟩

/-! ## Failed hard components -/

/-- Proper colorings of `C` in `s.proper C` are exactly the proper list colorings of `C` for
the hard neighbourhood map. -/
theorem de_proper_nonempty_iff (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) :
    (s.proper C).Nonempty ↔
      ∃ y : Fin s.g.n → ℕ, (∀ v ∈ C, y v ∈ s.g.L v) ∧
        ∀ v ∈ C, ∀ j ∈ hardNbr s v, y v ≠ y j := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := mem_proper_iff.mp hx
    refine ⟨x, fun v hv => ?_, fun v hv j hj => ?_⟩
    · have h := hx1 v
      rwa [if_pos hv] at h
    · have hjC : j ∈ C := hardNbr_subset_component s hC hv hj
      rcases mem_hardNbr.mp hj with h | h
      · exact hx2 (v, j) (Finset.mem_filter.mpr ⟨h, hv, hjC⟩)
      · exact fun he => hx2 (j, v) (Finset.mem_filter.mpr ⟨h, hjC, hv⟩) he.symm
  · rintro ⟨y, hyL, hyP⟩
    refine ⟨fun i => if i ∈ C then y i else 0, mem_proper_iff.mpr ⟨fun i => ?_, fun e he => ?_⟩⟩
    · by_cases hi : i ∈ C
      · rw [if_pos hi, if_pos hi]
        exact hyL i hi
      · rw [if_neg hi, if_neg hi]
        exact Finset.mem_singleton_self 0
    · obtain ⟨heE, he1, he2⟩ := Finset.mem_filter.mp he
      rw [if_pos he1, if_pos he2]
      exact hyP e.1 he1 e.2 (mem_hardNbr.mpr (Or.inl heE))

/-- **A hard component is failed iff the row span vanishes on a one-blank coloring.** -/
theorem failed_iff_eval (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges)
    {r : Fin s.g.n} (hr : r ∈ C) {X : Fin s.g.n → ℕ} (hX : OffProper (hardNbr s) s.g.L C X r) :
    C ∈ s.failed ↔ ∀ b ∈ rowSpan (hardNbr s) s.g.L C r (C.card - 1), evalX X b = 0 := by
  have hsym : ∀ i j, j ∈ hardNbr s i → i ∈ hardNbr s j := fun i j h =>
    mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp h))
  have hcard : ∀ v ∈ C, (hardNbr s v).card ≤ (s.g.L v).card := fun v _ =>
    hardDeg_le_card s hvalid hη0 hη1 v
  have hclos : ∀ v ∈ C, hardNbr s v ⊆ C := fun v hv => hardNbr_subset_component s hC hv
  have key := colorable_iff_eval hsym (notMem_hardNbr_self s) hcard hclos hr hX
  rw [← de_proper_nonempty_iff s hC] at key
  have hfail : C ∈ s.failed ↔ ¬ (s.proper C).Nonempty := by
    unfold Estimator.Setup.failed
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
  rw [hfail, key]
  constructor
  · intro h b hb
    by_contra hne
    exact h ⟨b, hb, hne⟩
  · rintro h ⟨b, hb, hne⟩
    exact hne (h b hb)

end Forest.Est
