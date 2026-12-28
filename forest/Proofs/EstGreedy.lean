import Proofs.EstDecideAlg
import Proofs.EstOrder

/-!
# Est: the greedy one-blank colouring and the combined decision

Corollary `count:family` of `paper/v4/main.tex`: *in each component choose a root `r` and
colour the other vertices greedily in nonincreasing distance from `r`.  Each has a later
neighbour.  Try the walks on the resulting one-blank colouring.*

* `greedyPick s x done v`: the least colour of `L v` not used by the hard neighbours of `v`
  already coloured (those in `done`), and `0` if there is none;
* `greedyBlank s r`: the greedy colouring of the class `cls s r` along
  `(hardOrder s r).dropLast` (the class by nonincreasing distance from `r`, without `r`), a
  `List.foldl` carrying the colouring and the set of coloured sites; all other sites keep `0`;
* `greedyBlank_offProper`: it is a proper list colouring of the class except at the blank `r`.
  When `v` is coloured, a hard neighbour of `v` is still uncoloured (`one_le_later`) and
  `hardDeg s v ≤ |L v|` (`hardDeg_le_card`), so a free colour remains;
* `failed_iff_greedy`: the decision criterion `failed_iff_layer` evaluated at `greedyBlank`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## The greedy colouring -/

/-- Least color of `L v` not used by the already colored hard neighbours (`0` if none). -/
def greedyPick (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (done : Finset (Fin s.g.n))
    (v : Fin s.g.n) : ℕ :=
  if h : ((s.g.L v).filter fun c => ∀ j ∈ hardNbr s v, j ∈ done → x j ≠ c).Nonempty then
    ((s.g.L v).filter fun c => ∀ j ∈ hardNbr s v, j ∈ done → x j ≠ c).min' h
  else 0

/-- Color the class of `r` in the order `hardOrder s r` except its last element `r`; every other
site keeps the value `0`. -/
def greedyBlank (s : Estimator.Setup) (r : Fin s.g.n) : Fin s.g.n → ℕ :=
  ((hardOrder s r).dropLast.foldl
    (fun (p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n)) v =>
      (Function.update p.1 v (greedyPick s p.1 p.2 v), insert v p.2))
    ((fun _ => 0), ∅)).1

/-! ## The fold, step by step -/

/-- One step of the fold defining `greedyBlank`. -/
def gr_step (s : Estimator.Setup) (p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n)) (v : Fin s.g.n) :
    (Fin s.g.n → ℕ) × Finset (Fin s.g.n) :=
  (Function.update p.1 v (greedyPick s p.1 p.2 v), insert v p.2)

/-- The initial state of the fold: nothing coloured, every value `0`. -/
def gr_init (s : Estimator.Setup) : (Fin s.g.n → ℕ) × Finset (Fin s.g.n) := ((fun _ => 0), ∅)

theorem gr_greedyBlank_eq (s : Estimator.Setup) (r : Fin s.g.n) :
    greedyBlank s r = ((hardOrder s r).dropLast.foldl (gr_step s) (gr_init s)).1 := rfl

/-- The state after the first `k` vertices of the order. -/
def gr_state (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    (Fin s.g.n → ℕ) × Finset (Fin s.g.n) :=
  ((hardOrder s r).take k).foldl (gr_step s) (gr_init s)

/-- The second component of the state records the processed sites. -/
theorem gr_fold_snd (s : Estimator.Setup) (l : List (Fin s.g.n)) :
    ∀ p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n), (l.foldl (gr_step s) p).2 = p.2 ∪ l.toFinset := by
  induction l with
  | nil => intro p; simp
  | cons a t ih =>
    intro p
    rw [List.foldl_cons, ih, List.toFinset_cons]
    show insert a p.2 ∪ t.toFinset = p.2 ∪ insert a t.toFinset
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem gr_state_snd (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    (gr_state s r k).2 = prefixSet s r k := by
  rw [gr_state, gr_fold_snd]
  show ∅ ∪ ((hardOrder s r).take k).toFinset = prefixSet s r k
  rw [Finset.empty_union]
  rfl

theorem gr_state_succ (s : Estimator.Setup) (r : Fin s.g.n) {k : ℕ}
    (hk : k < (hardOrder s r).length) :
    gr_state s r (k + 1) = gr_step s (gr_state s r k) (hardOrder s r)[k] := by
  unfold gr_state
  rw [List.take_succ_eq_append_getElem hk, List.foldl_concat]

/-! ## The invariant -/

/-- The invariant of the fold: zero off the processed set `D`, and a proper list colouring
on `D`. -/
def gr_Inv (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (D : Finset (Fin s.g.n)) : Prop :=
  (∀ v, v ∉ D → x v = 0) ∧ (∀ v ∈ D, x v ∈ s.g.L v) ∧
    ∀ v ∈ D, ∀ j ∈ hardNbr s v, j ∈ D → x v ≠ x j

/-- If some colour of `L v` is free, `greedyPick` returns a free colour of `L v`. -/
theorem gr_pick_spec (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (D : Finset (Fin s.g.n))
    (v : Fin s.g.n) (h : ∃ c ∈ s.g.L v, ∀ j ∈ hardNbr s v, j ∈ D → x j ≠ c) :
    greedyPick s x D v ∈ s.g.L v ∧ ∀ j ∈ hardNbr s v, j ∈ D → x j ≠ greedyPick s x D v := by
  obtain ⟨c, hc, hcf⟩ := h
  have hne : ((s.g.L v).filter fun c => ∀ j ∈ hardNbr s v, j ∈ D → x j ≠ c).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨hc, hcf⟩⟩
  rw [greedyPick, dif_pos hne]
  exact Finset.mem_filter.mp (Finset.min'_mem _ hne)

/-- One greedy step preserves the invariant, provided a colour of `L v` is free. -/
theorem gr_step_inv (s : Estimator.Setup) {x : Fin s.g.n → ℕ} {D : Finset (Fin s.g.n)}
    {v : Fin s.g.n} (hI : gr_Inv s x D) (hv : v ∉ D)
    (hfree : ∃ c ∈ s.g.L v, ∀ j ∈ hardNbr s v, j ∈ D → x j ≠ c) :
    gr_Inv s (Function.update x v (greedyPick s x D v)) (insert v D) := by
  obtain ⟨hcL, hcf⟩ := gr_pick_spec s x D v hfree
  have hneD : ∀ w ∈ D, w ≠ v := fun w hw h => hv (h ▸ hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v D)
    have hwD : w ∉ D := fun h => hw (Finset.mem_insert_of_mem h)
    rw [Function.update_of_ne hwv]
    exact hI.1 w hwD
  · intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hwD
    · rw [hwv, Function.update_self]
      exact hcL
    · rw [Function.update_of_ne (hneD w hwD)]
      exact hI.2.1 w hwD
  · intro w hw j hj hjD
    rcases Finset.mem_insert.mp hw with hwv | hwD
    · rcases Finset.mem_insert.mp hjD with hjv | hjD'
      · rw [hwv, hjv] at hj
        exact absurd hj (notMem_hardNbr_self s v)
      · rw [hwv] at hj ⊢
        rw [Function.update_self, Function.update_of_ne (hneD j hjD')]
        exact (hcf j hj hjD').symm
    · rcases Finset.mem_insert.mp hjD with hjv | hjD'
      · rw [hjv] at hj ⊢
        have hwN : w ∈ hardNbr s v := mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp hj))
        rw [Function.update_self, Function.update_of_ne (hneD w hwD)]
        exact hcf w hwN hwD
      · rw [Function.update_of_ne (hneD w hwD), Function.update_of_ne (hneD j hjD')]
        exact hI.2.2 w hwD j hj hjD'

/-- Only the last position of `hardOrder s r` carries the blank. -/
theorem gr_ne_blank (s : Estimator.Setup) (r : Fin s.g.n) {k : ℕ}
    (hk : k < (hardOrder s r).length - 1) : (hardOrder s r)[k]'(by omega) ≠ r := by
  intro h
  have heq : (hardOrder s r)[k]'(by omega)
      = (hardOrder s r)[(hardOrder s r).length - 1]'(by omega) := by
    rw [h, hardOrder_last s r]
  have := (hardOrder_nodup s r).getElem_inj_iff.mp heq
  omega

/-- **The invariant along the order.**  After the first `k` vertices (`k` short of the blank),
the state is a proper list colouring of `prefixSet s r k`, zero elsewhere. -/
theorem gr_state_inv (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (r : Fin s.g.n) :
    ∀ k, k ≤ (hardOrder s r).length - 1 → gr_Inv s (gr_state s r k).1 (prefixSet s r k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [prefixSet_zero]
    refine ⟨fun _ _ => rfl, fun v hv => absurd hv (Finset.notMem_empty v),
      fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | succ k ih =>
    intro hk
    have hkL : k < (hardOrder s r).length - 1 := by omega
    have hklen : k < (hardOrder s r).length := by omega
    obtain ⟨v, hv⟩ : ∃ v, (hardOrder s r)[k]'hklen = v := ⟨_, rfl⟩
    have hstate : gr_state s r (k + 1) = gr_step s (gr_state s r k) v := by
      rw [gr_state_succ s r hklen, hv]
    have hsucc : prefixSet s r (k + 1) = insert v (prefixSet s r k) := by
      rw [← hv]; exact prefixSet_succ s r hklen
    have hvnot : v ∉ prefixSet s r k := by
      rw [← hv]; exact notMem_prefixSet s r hklen (le_refl k)
    have hvne : v ≠ r := by rw [← hv]; exact gr_ne_blank s r hkL
    have h1 : 1 ≤ later s r k := one_le_later s r hklen (by rw [hv]; exact hvne)
    have h2 : later s r k + (hardNbr s v ∩ prefixSet s r k).card = hardDeg s v := by
      have h := later_add_earlier s r k
      rwa [vtx_eq s r hklen, hv] at h
    have h3 := hardDeg_le_card s hvalid hη0 hη1 v
    have hI := ih (by omega)
    set x := (gr_state s r k).1 with hx
    have h4 : ((hardNbr s v ∩ prefixSet s r k).image x).card < (s.g.L v).card :=
      lt_of_le_of_lt Finset.card_image_le (by omega)
    have hns : ¬ (s.g.L v ⊆ (hardNbr s v ∩ prefixSet s r k).image x) := fun hsub =>
      absurd (Finset.card_le_card hsub) (by omega)
    obtain ⟨c, hcL, hcn⟩ := Finset.not_subset.mp hns
    have hfree : ∃ c ∈ s.g.L v, ∀ j ∈ hardNbr s v, j ∈ prefixSet s r k → x j ≠ c := by
      refine ⟨c, hcL, fun j hj hjP hxc => hcn ?_⟩
      rw [← hxc]
      exact Finset.mem_image_of_mem x (Finset.mem_inter.mpr ⟨hj, hjP⟩)
    rw [hstate, hsucc]
    show gr_Inv s (Function.update x v (greedyPick s x (gr_state s r k).2 v))
      (insert v (prefixSet s r k))
    rw [gr_state_snd]
    exact gr_step_inv s hI hvnot hfree

/-- The greedy colouring is the state just before the blank. -/
theorem gr_greedyBlank_state (s : Estimator.Setup) (r : Fin s.g.n) :
    greedyBlank s r = (gr_state s r ((hardOrder s r).length - 1)).1 := by
  rw [gr_greedyBlank_eq, List.dropLast_eq_take]
  rfl

/-- The invariant for `greedyBlank`: a proper list colouring of the class minus the blank,
zero elsewhere. -/
theorem gr_greedyBlank_inv (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (r : Fin s.g.n) : gr_Inv s (greedyBlank s r) ((cls s r).erase r) := by
  have hI := gr_state_inv s hvalid hη0 hη1 r ((hardOrder s r).length - 1) (le_refl _)
  rw [prefixSet_last s (cls_mem_components s r) (mem_cls_self s r)] at hI
  rw [gr_greedyBlank_state]
  exact hI

/-- Off the class minus the blank, `greedyBlank` is `0`. -/
theorem gr_greedyBlank_zero (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (r : Fin s.g.n) {v : Fin s.g.n} (hv : v ∉ (cls s r).erase r) :
    greedyBlank s r v = 0 :=
  (gr_greedyBlank_inv s hvalid hη0 hη1 r).1 v hv

/-! ## Correctness and the combined decision -/

/-- **The greedy colouring is a one-blank colouring of the class of `r`.** -/
theorem greedyBlank_offProper (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (r : Fin s.g.n) :
    OffProper (hardNbr s) s.g.L (cls s r) (greedyBlank s r) r := by
  have hI := gr_greedyBlank_inv s hvalid hη0 hη1 r
  refine ⟨fun i hi hir => hI.2.1 i (Finset.mem_erase.mpr ⟨hir, hi⟩),
    fun i hi j hj hir hjr => hI.2.2 i (Finset.mem_erase.mpr ⟨hir, hi⟩) j hj
      (Finset.mem_erase.mpr ⟨hjr, hardNbr_subset_component s (cls_mem_components s r) hi hj⟩)⟩

/-- **Corollary `count:family`.**  The class of `r` has failed iff every echelon basis vector
of the walk span at the blank `r` vanishes on the greedy one-blank colouring. -/
theorem failed_iff_greedy (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (r : Fin s.g.n) :
    cls s r ∈ s.failed ↔
      ∀ pb ∈ layerBasis (hardNbr s) s.g.L (cls s r) ((cls s r).card - 1) r,
        evalX (greedyBlank s r) (flatRow.symm pb.2) = 0 :=
  failed_iff_layer s hvalid hη0 hη1 (cls_mem_components s r) (mem_cls_self s r)
    (greedyBlank_offProper s hvalid hη0 hη1 r)

end Forest.Est
