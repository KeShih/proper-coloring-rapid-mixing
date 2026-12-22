import Potts.Counting.Basic

/-! # One step of the weighted repair (outer 01 §2; COUNT.md §3, second paragraph)

Fix a set of hard edges `H ⊆ E(G)`. A state is an assignment of a public list
label or the own private blank to every site, proper on `H`.

* `legal H A z v`: the public names at `v` used by no `H`-neighbor. There are at
  least `|A v| - deg_H v` of them (`card_legal`).
* Saturation (`saturated`): if `deg_H v ≤ |A v|` and no name is legal, the
  `H`-neighbors carry distinct public labels exhausting `A v`.
* `shift_step`: at a blank tight site with no legal name, move the label of the
  next path site into the vacancy and blank that site. The state stays proper,
  the number of blanks is unchanged and the soft weight does not decrease
  (non-tiny edges at the tight site are neutral).
* `fill_step`: filling a blank with a legal name keeps properness, removes one
  blank, and multiplies the soft weight by the fill factor `fillF`.
* `exists_good_fill`: at a loose site some name among at least
  `|A v| - d_F(v)` candidates has fill factor at least `η²` (mean of `-log`
  over the candidates at most `2 log(1/η)`, by the chord bound and
  `η (deg v + 2) ≤ 1`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `H`-legal public names at `v` in the state `z`. -/
def legal (H : Finset (Sym2 V)) (A : V → Finset ℕ) (z : V → ℕ) (v : V) : Finset ℕ :=
  (A v).filter (fun a => ∀ w, (hard H).Adj v w → z w ≠ a)

/-- The soft fill factor of the name `c` at `v`: the product of the non-tiny
factors of the edges from `v` to sites labelled `c`. -/
def fillF (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (z : V → ℕ) (v : V)
    (c : ℕ) : ℝ :=
  ∏ w ∈ G.neighborFinset v, if z w = c ∧ η ≤ β s(v, w) then β s(v, w) else 1

/-- The soft factor of the edge `e` in the state `x`. -/
def softFactor (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (x : V → ℕ)
    (e : Sym2 V) : ℝ :=
  if e ∈ mono G x ∧ η ≤ β e then β e else 1

section Steps

variable {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {η : ℝ} {A : V → Finset ℕ}
  {p : ℕ} {H : Finset (Sym2 V)}

theorem softW_eq_prod_edges (x : V → ℕ) :
    softW G β η x = ∏ e ∈ G.edgeFinset, softFactor G β η x e := by
  rw [softW, prod_filter, ← prod_subset (mono_subset x) (fun e _ he => by simp [softFactor, he])]
  exact prod_congr rfl fun e he => by simp [softFactor, he]

/-- Splitting the soft weight at a site `v`. -/
theorem softW_split (x : V → ℕ) (v : V) :
    softW G β η x = (∏ w ∈ G.neighborFinset v, softFactor G β η x s(v, w)) *
      ∏ e ∈ G.edgeFinset.filter (fun e => v ∉ e), softFactor G β η x e := by
  rw [softW_eq_prod_edges, ← prod_filter_mul_prod_filter_not G.edgeFinset (fun e => v ∈ e),
    ← G.incidenceFinset_eq_filter, prod_incidenceFinset]

/-- An edge at a site carrying its own blank is never monochromatic. -/
theorem not_mem_mono_of_blank (hA : ∀ v, A v ⊆ range p) {y : V → ℕ} (hy : y ∈ states A p)
    {a b : V} (hab : G.Adj a b) (ha : y a = blank p a) : s(a, b) ∉ mono G y := by
  intro h
  rw [mem_mono_mk] at h
  exact hab.ne (eq_of_label_eq_blank hA hy (h.2 ▸ ha)).symm

theorem card_legal (z : V → ℕ) (v : V) :
    (A v).card ≤ (legal H A z v).card + (hard H).degree v := by
  classical
  have hsub : A v ⊆ legal H A z v ∪ ((hard H).neighborFinset v).image z := by
    intro a ha
    by_cases h : ∀ w, (hard H).Adj v w → z w ≠ a
    · exact mem_union_left _ (mem_filter.2 ⟨ha, h⟩)
    · push Not at h
      obtain ⟨w, hw, hza⟩ := h
      exact mem_union_right _ (mem_image.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, hza⟩)
  calc (A v).card ≤ (legal H A z v ∪ ((hard H).neighborFinset v).image z).card := card_le_card hsub
    _ ≤ (legal H A z v).card + (((hard H).neighborFinset v).image z).card := card_union_le _ _
    _ ≤ _ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_left card_image_le _

/-- Saturation at a site with no legal name. -/
theorem saturated {z : V → ℕ} {v : V} (hdeg : (hard H).degree v ≤ (A v).card)
    (hleg : legal H A z v = ∅) {u : V} (hu : (hard H).Adj v u) :
    z u ∈ A v ∧ ∀ w, (hard H).Adj v w → z w = z u → w = u := by
  classical
  set N := (hard H).neighborFinset v
  have hsub : A v ⊆ N.image z := by
    intro a ha
    have hna : a ∉ legal H A z v := by simp [hleg]
    have : ¬ ∀ w, (hard H).Adj v w → z w ≠ a := fun h => hna (mem_filter.2 ⟨ha, h⟩)
    push Not at this
    obtain ⟨w, hw, hza⟩ := this
    exact mem_image.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, hza⟩
  have hN : N.card = (hard H).degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
  have h1 : (N.image z).card ≤ N.card := card_image_le
  have h2 : (A v).card ≤ (N.image z).card := card_le_card hsub
  have heq : A v = N.image z := eq_of_subset_of_card_le hsub (by omega)
  have hinj : Set.InjOn z N := card_image_iff.1 (by omega)
  have huN : u ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 hu
  refine ⟨heq ▸ mem_image_of_mem z huN, fun w hw hzw => ?_⟩
  exact hinj ((SimpleGraph.mem_neighborFinset _ _ _).2 hw) huN hzw

/-- The shift at a tight site. -/
theorem shift_step (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hH : H ⊆ G.edgeFinset) {z : V → ℕ} (hz : z ∈ states A p) (hzH : Disjoint (mono G z) H)
    {v u : V} (hzv : z v = blank p v) (hvu : (hard H).Adj v u) (hzu : z u ∈ A v)
    (huniq : ∀ w, (hard H).Adj v w → z w = z u → w = u)
    (hneutral : ∀ w, G.Adj v w → η ≤ β s(v, w) → β s(v, w) = 1) :
    Function.update (Function.update z v (z u)) u (blank p u) ∈ states A p ∧
      Disjoint (mono G (Function.update (Function.update z v (z u)) u (blank p u))) H ∧
      (blanks p (Function.update (Function.update z v (z u)) u (blank p u))).card =
        (blanks p z).card ∧
      softW G β η z ≤ softW G β η (Function.update (Function.update z v (z u)) u (blank p u)) := by
  have hvu' : v ≠ u := hvu.ne
  set c := z u with hc
  set z' := Function.update (Function.update z v c) u (blank p u) with hz'
  have hz'u : z' u = blank p u := by simp [z']
  have hz'v : z' v = c := by simp [z', hvu']
  have hz'w : ∀ w, w ≠ u → w ≠ v → z' w = z w := by
    intro w h1 h2; simp [z', h1, h2]
  have hst : z' ∈ states A p := by
    rw [mem_states]
    intro w
    by_cases h1 : w = u
    · rw [h1]; exact Or.inl hz'u
    by_cases h2 : w = v
    · rw [h2, hz'v]; exact Or.inr hzu
    rw [hz'w w h1 h2]
    exact mem_states.1 hz w
  have hzH' := (disjoint_mono_iff hH).1 hzH
  have hprop : Disjoint (mono G z') H := by
    rw [disjoint_mono_iff hH]
    intro a b hab
    have key : ∀ a b, (hard H).Adj a b → a = u → z' a ≠ z' b := by
      intro a b hab ha he
      rw [ha, hz'u] at he
      exact hab.ne (ha.trans (eq_of_label_eq_blank hA hst he.symm).symm)
    have key2 : ∀ a b, (hard H).Adj a b → a = v → b ≠ u → z' a ≠ z' b := by
      intro a b hab ha hb he
      have hbv : b ≠ v := fun h => hab.ne (ha.trans h.symm)
      rw [ha, hz'v, hz'w b hb hbv] at he
      exact hb (huniq b (ha ▸ hab) he.symm)
    by_cases hau : a = u
    · exact key a b hab hau
    by_cases hbu : b = u
    · exact fun h => key b a hab.symm hbu h.symm
    by_cases hav : a = v
    · exact key2 a b hab hav hbu
    by_cases hbv : b = v
    · exact fun h => key2 b a hab.symm hbv hau h.symm
    rw [hz'w a hau hav, hz'w b hbu hbv]
    exact hzH' a b hab
  have hblanks : blanks p z' = insert u ((blanks p z).erase v) := by
    ext w
    rw [mem_insert, mem_erase, mem_blanks, mem_blanks]
    by_cases h1 : w = u
    · rw [h1]; simp [hz'u]
    by_cases h2 : w = v
    · rw [h2, hz'v]
      simp only [not_true_eq_false, false_and, or_false, ne_eq]
      constructor
      · intro h; exact absurd (h ▸ hzu) (blank_notMem_list hA v v)
      · intro h; exact absurd h hvu'
    rw [hz'w w h1 h2]
    simp [h1, h2]
  have hvb : v ∈ blanks p z := mem_blanks.2 hzv
  have hub : u ∉ (blanks p z).erase v := by
    intro h
    have := mem_blanks.1 (mem_of_mem_erase h)
    exact blank_notMem_list hA u v (this ▸ hzu)
  refine ⟨hst, hprop, ?_, ?_⟩
  · rw [hblanks, card_insert_of_notMem hub, card_erase_add_one hvb]
  · rw [softW_eq_prod_edges, softW_eq_prod_edges]
    apply prod_le_prod
    · intro e he
      unfold softFactor
      split_ifs
      exacts [(hβ e he).1, zero_le_one]
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
      have hab : G.Adj a b := by simpa using he
      unfold softFactor
      by_cases hu : a = u ∨ b = u
      · have hn : s(a, b) ∉ mono G z' := by
          rcases hu with h | h
          · rw [h] at hab ⊢; exact not_mem_mono_of_blank hA hst hab hz'u
          · rw [h] at hab ⊢; rw [Sym2.eq_swap]; exact not_mem_mono_of_blank hA hst hab.symm hz'u
        simp only [hn, false_and, if_false]
        split_ifs
        exacts [(hβ _ he).2, le_rfl]
      push Not at hu
      by_cases hv : a = v ∨ b = v
      · have hn : s(a, b) ∉ mono G z := by
          rcases hv with h | h
          · rw [h] at hab ⊢; exact not_mem_mono_of_blank hA hz hab hzv
          · rw [h] at hab ⊢; rw [Sym2.eq_swap]; exact not_mem_mono_of_blank hA hz hab.symm hzv
        simp only [hn, false_and, if_false]
        split_ifs with h
        · rcases hv with hv | hv
          · rw [hv] at hab h ⊢; rw [hneutral b hab h.2]
          · rw [hv, Sym2.eq_swap] at h ⊢; rw [hv] at hab; rw [hneutral a hab.symm h.2]
        · exact le_rfl
      push Not at hv
      have : s(a, b) ∈ mono G z' ↔ s(a, b) ∈ mono G z := by
        rw [mem_mono_mk, mem_mono_mk, hz'w a hu.1 hv.1, hz'w b hu.2 hv.2]
      simp only [this]
      exact le_rfl

/-- Filling a blank with a legal name. -/
theorem fill_step (hA : ∀ v, A v ⊆ range p) (hH : H ⊆ G.edgeFinset) {z : V → ℕ}
    (hz : z ∈ states A p) (hzH : Disjoint (mono G z) H) {v : V} (hzv : z v = blank p v)
    {c : ℕ} (hc : c ∈ legal H A z v) :
    Function.update z v c ∈ states A p ∧ Disjoint (mono G (Function.update z v c)) H ∧
      (blanks p (Function.update z v c)).card + 1 = (blanks p z).card ∧
      softW G β η (Function.update z v c) = softW G β η z * fillF G β η z v c := by
  obtain ⟨hcA, hcleg⟩ := mem_filter.1 hc
  set y := Function.update z v c with hy
  have hyv : y v = c := by simp [y]
  have hyw : ∀ w, w ≠ v → y w = z w := by intro w h; simp [y, h]
  have hst : y ∈ states A p := by
    rw [mem_states]
    intro w
    by_cases h : w = v
    · rw [h, hyv]; exact Or.inr hcA
    rw [hyw w h]; exact mem_states.1 hz w
  have hzH' := (disjoint_mono_iff hH).1 hzH
  have hprop : Disjoint (mono G y) H := by
    rw [disjoint_mono_iff hH]
    intro a b hab
    have key : ∀ a b, (hard H).Adj a b → a = v → y a ≠ y b := by
      intro a b hab ha he
      have hbv : b ≠ v := fun h => hab.ne (ha.trans h.symm)
      rw [ha, hyv, hyw b hbv] at he
      exact hcleg b (ha ▸ hab) he.symm
    by_cases hav : a = v
    · exact key a b hab hav
    by_cases hbv : b = v
    · exact fun h => key b a hab.symm hbv h.symm
    rw [hyw a hav, hyw b hbv]
    exact hzH' a b hab
  have hblanks : blanks p y = (blanks p z).erase v := by
    ext w
    rw [mem_erase, mem_blanks, mem_blanks]
    by_cases h : w = v
    · rw [h, hyv]
      simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      intro h'; exact blank_notMem_list hA v v (h' ▸ hcA)
    rw [hyw w h]
    simp [h]
  refine ⟨hst, hprop, by rw [hblanks]; exact card_erase_add_one (mem_blanks.2 hzv), ?_⟩
  rw [softW_split y v, softW_split z v]
  have h1 : ∏ w ∈ G.neighborFinset v, softFactor G β η z s(v, w) = 1 := by
    refine prod_eq_one fun w hw => ?_
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    simp [softFactor, not_mem_mono_of_blank hA hz hvw hzv]
  have h2 : ∏ w ∈ G.neighborFinset v, softFactor G β η y s(v, w) = fillF G β η z v c := by
    refine prod_congr rfl fun w hw => ?_
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have hm : s(v, w) ∈ mono G y ↔ z w = c := by
      rw [mem_mono_mk, hyv, hyw w hvw.ne.symm]
      exact ⟨fun h => h.2.symm, fun h => ⟨hvw, h.symm⟩⟩
    simp only [softFactor, hm]
  have h3 : ∏ e ∈ G.edgeFinset.filter (fun e => v ∉ e), softFactor G β η y e =
      ∏ e ∈ G.edgeFinset.filter (fun e => v ∉ e), softFactor G β η z e := by
    refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
    have hv : v ∉ s(a, b) := (mem_filter.1 he).2
    rw [Sym2.mem_iff, not_or] at hv
    have : s(a, b) ∈ mono G y ↔ s(a, b) ∈ mono G z := by
      rw [mem_mono_mk, mem_mono_mk, hyw a (Ne.symm hv.1), hyw b (Ne.symm hv.2)]
    simp only [softFactor, this]
  rw [h1, h2, h3]
  ring

theorem fillF_nonneg (hβ0 : ∀ e ∈ G.edgeFinset, 0 ≤ β e) (z : V → ℕ) (v : V) (c : ℕ) :
    0 ≤ fillF G β η z v c := by
  refine prod_nonneg fun w hw => ?_
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
  split_ifs
  · exact hβ0 _ (by simpa using hvw)
  · exact zero_le_one

/-- At a site whose non-tiny edges are neutral every fill factor is one. -/
theorem fillF_eq_one {v : V} (hneutral : ∀ w, G.Adj v w → η ≤ β s(v, w) → β s(v, w) = 1)
    (z : V → ℕ) (c : ℕ) : fillF G β η z v c = 1 := by
  refine prod_eq_one fun w hw => ?_
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
  split_ifs with h
  · exact hneutral w hvw h.2
  · rfl

/-- At a loose site some candidate name has fill factor at least `η²`. -/
theorem exists_good_fill (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) {v : V}
    (hspare : 0 ≤ effSpare G β A v) (hη : 0 < η) (hdeg : η * (G.degree v + 2) ≤ 1)
    (hloose : Loose G β η A v) {P : Finset ℕ} (hP : (A v).card ≤ P.card + tinyDeg G β η v)
    (z : V → ℕ) : ∃ c ∈ P, η ^ 2 ≤ fillF G β η z v c := by
  classical
  set N := G.neighborFinset v
  set L := -Real.log η with hL
  have hdeg' : (G.degree v : ℝ) ≥ tinyDeg G β η v := by
    exact_mod_cast SimpleGraph.degree_le_of_le tinyGraph_le
  have hη1 : η < 1 := by nlinarith [(G.degree v).cast_nonneg (α := ℝ)]
  have hη2 : η ≤ 1 / 2 := by nlinarith [(G.degree v).cast_nonneg (α := ℝ)]
  have hL0 : 0 ≤ L := by rw [hL, neg_nonneg]; exact Real.log_nonpos hη.le hη1.le
  have hadj : ∀ w ∈ N, G.Adj v w := fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).1 hw
  have hedge : ∀ w ∈ N, s(v, w) ∈ G.edgeFinset := fun w hw => by simpa using hadj w hw
  -- the factors and their logarithms
  have hfac_pos : ∀ c, ∀ w ∈ N,
      0 < (if z w = c ∧ η ≤ β s(v, w) then β s(v, w) else 1) := by
    intro c w _
    split_ifs with h
    · exact lt_of_lt_of_le hη h.2
    · exact one_pos
  have hlog : ∀ c, -Real.log (fillF G β η z v c) =
      ∑ w ∈ N, if z w = c ∧ η ≤ β s(v, w) then -Real.log (β s(v, w)) else 0 := by
    intro c
    rw [fillF, Real.log_prod (fun w hw => (hfac_pos c w hw).ne'), ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  -- summing over the candidate names
  have hsum : ∑ c ∈ P, -Real.log (fillF G β η z v c) ≤
      ∑ w ∈ N.filter (fun w => η ≤ β s(v, w)), -Real.log (β s(v, w)) := by
    simp_rw [hlog]
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun w hw => ?_
    have hrw : ∀ c, (if z w = c ∧ η ≤ β s(v, w) then -Real.log (β s(v, w)) else 0) =
        if z w = c then (if η ≤ β s(v, w) then -Real.log (β s(v, w)) else 0) else 0 := by
      intro c; by_cases h1 : z w = c <;> by_cases h2 : η ≤ β s(v, w) <;> simp [h1, h2]
    simp_rw [hrw]
    rw [sum_ite_eq]
    by_cases h2 : η ≤ β s(v, w)
    · simp only [h2, if_true]
      split_ifs
      · exact le_rfl
      · rw [neg_nonneg]; exact Real.log_nonpos (hη.le.trans h2) (hβ _ (hedge w hw)).2
    · simp [h2]
  -- the chord bound
  have hchord : ∑ w ∈ N.filter (fun w => η ≤ β s(v, w)), -Real.log (β s(v, w)) ≤
      (∑ w ∈ N.filter (fun w => η ≤ β s(v, w)), (1 - β s(v, w))) * (L / (1 - η)) := by
    rw [sum_mul]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hwN, hwη⟩ := mem_filter.1 hw
    have := neg_log_le_chord hη hη1 hwη (hβ _ (hedge w hwN)).2
    calc -Real.log (β s(v, w)) ≤ (1 - β s(v, w)) / (1 - η) * L := this
      _ = (1 - β s(v, w)) * (L / (1 - η)) := by ring
  have hsoft := soft_penalty_le (η := η) hspare
  -- arithmetic
  have hloose' : (tinyDeg G β η v : ℝ) + 1 ≤ (A v).card := by
    have : tinyDeg G β η v + 1 ≤ (A v).card := hloose
    exact_mod_cast this
  have hP' : ((A v).card : ℝ) ≤ P.card + tinyDeg G β η v := by exact_mod_cast hP
  set d : ℝ := (tinyDeg G β η v : ℝ)
  set g : ℝ := (A v).card - d
  have hg1 : 1 ≤ g := by linarith
  have hkey : g + η * d ≤ 2 * g * (1 - η) := by nlinarith
  have hbound : ∑ c ∈ P, -Real.log (fillF G β η z v c) ≤ ∑ c ∈ P, 2 * L := by
    rw [sum_const, nsmul_eq_mul]
    have h1η : 0 < 1 - η := by linarith
    have hs : (∑ w ∈ N.filter (fun w => η ≤ β s(v, w)), (1 - β s(v, w))) ≤ g + η * d := by
      have : (A v).card - (1 - η) * d = g + η * d := by ring
      linarith
    have hs' : (∑ w ∈ N.filter (fun w => η ≤ β s(v, w)), (1 - β s(v, w))) * (L / (1 - η)) ≤
        (g + η * d) * (L / (1 - η)) :=
      mul_le_mul_of_nonneg_right hs (div_nonneg hL0 h1η.le)
    have hs'' : (g + η * d) * (L / (1 - η)) ≤ 2 * g * L := by
      rw [mul_div_assoc', div_le_iff₀ h1η]
      nlinarith
    have hgP : g ≤ P.card := by linarith
    nlinarith
  have hPne : P.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < P.card := by linarith
    exact_mod_cast this
  obtain ⟨c, hcP, hc⟩ := exists_le_of_sum_le hPne hbound
  refine ⟨c, hcP, ?_⟩
  have hpos : 0 < fillF G β η z v c := prod_pos (hfac_pos c)
  rw [← Real.log_le_log_iff (by positivity) hpos, Real.log_pow]
  push_cast
  linarith

end Steps

end

end Potts.Counting
