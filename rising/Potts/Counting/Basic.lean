import Potts.Mixing.Defs

/-! # Tiny edges, tight sites and soft weights

Common definitions for the tiny-edge decomposition and the uniform weighted
repair bound of the heterogeneous List Potts FPRAS (outer 01, §§1–2; audit
COUNT.md §3).

* `tinyGraph G β η` is the spanning graph `F` of the *tiny* edges `β e < η`;
  `tinyEdges` is its edge set and `tinyDeg i = d_F(i)`.
* A site is `Tight` when `|A i| = d_F(i)` and `Loose` when `d_F(i) < |A i|`.
  Under the effective-degree hypothesis and `η (deg i + 2) ≤ 1` every site is
  one of the two (`tinyDeg_le_card`).
* `softW G β η x` is the product of `β e` over the monochromatic *non-tiny*
  edges of `x` (the "retained soft weight").
* `sum_le_of_charging` is the abstract charging (injective encoding) lemma and
  `neg_log_le_chord` the chord bound for `-log` on `[η, 1]`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Labels and states -/

section Labels

variable {A : V → Finset ℕ} {p : ℕ}

theorem blank_inj {u v : V} (h : blank p u = blank p v) : u = v := by
  unfold blank at h
  exact (Fintype.equivFin V).injective (Fin.ext (by omega))

theorem blank_notMem_list (hA : ∀ v, A v ⊆ range p) (u v : V) : blank p u ∉ A v := by
  intro h
  have := mem_range.1 (hA v h)
  unfold blank at this
  omega

theorem mem_states {x : V → ℕ} : x ∈ states A p ↔ ∀ v, x v = blank p v ∨ x v ∈ A v := by
  simp [states, fullList, Fintype.mem_piFinset]

theorem mem_blanks {x : V → ℕ} {v : V} : v ∈ blanks p x ↔ x v = blank p v := by
  simp [blanks]

/-- In a state, the label `blank p u` is carried by `u` only. -/
theorem eq_of_label_eq_blank (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    {w u : V} (h : x w = blank p u) : w = u := by
  rcases mem_states.1 hx w with h' | h'
  · exact (blank_inj (h'.symm.trans h)).symm ▸ rfl
  · exact absurd (h ▸ h') (blank_notMem_list hA u w)

end Labels

/-! ### Monochromatic edges and incidences -/

section Graph

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_mono_mk {x : V → ℕ} {u v : V} : s(u, v) ∈ mono G x ↔ G.Adj u v ∧ x u = x v := by
  simp [mono]

theorem mono_subset (x : V → ℕ) : mono G x ⊆ G.edgeFinset := filter_subset _ _

/-- Properness on the hard graph of an edge set `H ⊆ E(G)`. -/
theorem disjoint_mono_iff {H : Finset (Sym2 V)} (hH : H ⊆ G.edgeFinset) {x : V → ℕ} :
    Disjoint (mono G x) H ↔ ∀ u w, (hard H).Adj u w → x u ≠ x w := by
  constructor
  · intro hd u w huw hx
    rw [hard_adj] at huw
    have hG : G.Adj u w := by
      have := hH huw.1
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact Finset.disjoint_left.1 hd (mem_mono_mk.2 ⟨hG, hx⟩) huw.1
  · intro h
    rw [Finset.disjoint_left]
    intro e he heH
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_mono_mk] at he
      exact h u w (hard_adj.2 ⟨heH, he.1.ne⟩) he.2

theorem incidenceFinset_eq_image (i : V) :
    G.incidenceFinset i = (G.neighborFinset i).image (fun w => s(i, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_incidenceFinset, mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · intro he
      rcases (SimpleGraph.mk'_mem_incidenceSet_iff G).1 he with ⟨hab, hi⟩
      rcases hi with rfl | rfl
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hw, hwe⟩
      rw [← hwe]
      exact (SimpleGraph.mk'_mem_incidenceSet_left_iff G).2 hw

theorem sum_incidenceFinset {M : Type*} [AddCommMonoid M] (f : Sym2 V → M) (i : V) :
    ∑ e ∈ G.incidenceFinset i, f e = ∑ w ∈ G.neighborFinset i, f s(i, w) := by
  rw [incidenceFinset_eq_image, sum_image]
  intro a _ b _ h
  exact Sym2.congr_right.1 h

theorem prod_incidenceFinset {M : Type*} [CommMonoid M] (f : Sym2 V → M) (i : V) :
    ∏ e ∈ G.incidenceFinset i, f e = ∏ w ∈ G.neighborFinset i, f s(i, w) := by
  rw [incidenceFinset_eq_image, prod_image]
  intro a _ b _ h
  exact Sym2.congr_right.1 h

end Graph

/-! ### Tiny graph, tight and loose sites -/

section Tiny

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (A : V → Finset ℕ)

/-- The tiny graph `F`: the edges of `G` with factor below `η`. -/
def tinyGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ β s(u, v) < η
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

instance : DecidableRel (tinyGraph G β η).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ β s(u, v) < η) Iff.rfl

/-- The tiny edges, as a set of edges of `G`. -/
def tinyEdges : Finset (Sym2 V) := G.edgeFinset.filter (fun e => β e < η)

/-- The tiny degree `d_F(i)`. -/
abbrev tinyDeg (i : V) : ℕ := (tinyGraph G β η).degree i

/-- A tight site: `|A i| = d_F(i)`. -/
def Tight (i : V) : Prop := (A i).card = tinyDeg G β η i

/-- A loose site: `d_F(i) < |A i|`. -/
def Loose (i : V) : Prop := tinyDeg G β η i < (A i).card

instance : DecidablePred (Tight G β η A) := fun i => by unfold Tight; infer_instance

instance : DecidablePred (Loose G β η A) := fun i => by unfold Loose; infer_instance

/-- Soft weight: product of `β e` over the monochromatic non-tiny edges of `x`. -/
def softW (x : V → ℕ) : ℝ := ∏ e ∈ (mono G x).filter (fun e => η ≤ β e), β e

variable {G β η A}

@[simp] theorem tinyGraph_adj {u v : V} : (tinyGraph G β η).Adj u v ↔ G.Adj u v ∧ β s(u, v) < η :=
  Iff.rfl

theorem tinyGraph_le : tinyGraph G β η ≤ G := fun _ _ h => h.1

theorem mem_tinyEdges_mk {u v : V} : s(u, v) ∈ tinyEdges G β η ↔ G.Adj u v ∧ β s(u, v) < η := by
  simp [tinyEdges]

theorem tinyGraph_neighborFinset (i : V) :
    (tinyGraph G β η).neighborFinset i = (G.neighborFinset i).filter (fun w => β s(i, w) < η) := by
  ext w
  simp

/-- The effective-spare hypothesis in neighbor form. -/
theorem sum_penalty_le (hspare : 0 ≤ effSpare G β A i) :
    ∑ w ∈ G.neighborFinset i, (1 - β s(i, w)) ≤ (A i).card := by
  have := hspare
  unfold effSpare at this
  rw [sum_incidenceFinset (fun e => 1 - β e)] at this
  linarith

/-- The soft (non-tiny) penalty at `i` is at most `|A i| - (1 - η) d_F(i)`. -/
theorem soft_penalty_le (hspare : 0 ≤ effSpare G β A i) :
    ∑ w ∈ (G.neighborFinset i).filter (fun w => η ≤ β s(i, w)), (1 - β s(i, w)) ≤
      (A i).card - (1 - η) * tinyDeg G β η i := by
  have htot := sum_penalty_le hspare
  rw [← sum_filter_add_sum_filter_not (G.neighborFinset i) (fun w => β s(i, w) < η)] at htot
  have htiny : (1 - η) * (tinyDeg G β η i : ℝ) ≤
      ∑ w ∈ (G.neighborFinset i).filter (fun w => β s(i, w) < η), (1 - β s(i, w)) := by
    rw [tinyDeg, ← SimpleGraph.card_neighborFinset_eq_degree, tinyGraph_neighborFinset, mul_comm,
      ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w hw => by linarith [(mem_filter.1 hw).2]
  have hsoft : ∑ w ∈ (G.neighborFinset i).filter (fun w => ¬ β s(i, w) < η), (1 - β s(i, w)) =
      ∑ w ∈ (G.neighborFinset i).filter (fun w => η ≤ β s(i, w)), (1 - β s(i, w)) := by
    simp only [not_lt]
  linarith

/-- Integrality: `d_F(i) ≤ |A i|`. -/
theorem tinyDeg_le_card (hβ : ∀ e ∈ G.edgeFinset, β e ≤ 1) (hspare : 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hdeg : η * (G.degree i + 2) ≤ 1) : tinyDeg G β η i ≤ (A i).card := by
  have hsoft := soft_penalty_le hspare (η := η)
  have hnn : 0 ≤ ∑ w ∈ (G.neighborFinset i).filter (fun w => η ≤ β s(i, w)), (1 - β s(i, w)) := by
    refine sum_nonneg fun w hw => ?_
    have hadj : G.Adj i w := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hw).1
    have := hβ _ (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet])
    linarith
  have hdF : (tinyDeg G β η i : ℝ) ≤ G.degree i := by
    exact_mod_cast SimpleGraph.degree_le_of_le tinyGraph_le
  have : (tinyDeg G β η i : ℝ) < (A i).card + 1 := by nlinarith
  exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)

theorem tight_or_loose (hβ : ∀ e ∈ G.edgeFinset, β e ≤ 1) (hspare : 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hdeg : η * (G.degree i + 2) ≤ 1) : Tight G β η A i ∨ Loose G β η A i := by
  rcases (tinyDeg_le_card hβ hspare hη hdeg).eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

theorem not_tight_of_loose {i : V} (h : Loose G β η A i) : ¬ Tight G β η A i := by
  unfold Loose at h; unfold Tight; omega

theorem degree_add_two_le (hηΔ : η * (G.maxDegree + 2) ≤ 1) (hη : 0 ≤ η) (i : V) :
    η * (G.degree i + 2) ≤ 1 := by
  have : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree i
  nlinarith [mul_le_mul_of_nonneg_left this hη]

theorem softW_nonneg (hη : 0 ≤ η) (x : V → ℕ) : 0 ≤ softW G β η x :=
  prod_nonneg fun _ he => hη.trans (mem_filter.1 he).2

end Tiny

/-! ### Charging and the chord bound -/

/-- Abstract charging: if every `x ∈ S` charges some `y ∈ T` with a code in `C`,
loses at most the factor `c0`, and `x` is determined by its code and `y`, then
`Σ_S f ≤ |C| / c0 · Σ_T g`. -/
theorem sum_le_of_charging {α β γ : Type*} (S : Finset α) (T : Finset β) (C : Finset γ)
    (f : α → ℝ) (g : β → ℝ) (c0 : ℝ) (hc0 : 0 < c0) (hg : ∀ y ∈ T, 0 ≤ g y)
    (Rel : α → γ → β → Prop)
    (hex : ∀ x ∈ S, ∃ c ∈ C, ∃ y ∈ T, c0 * f x ≤ g y ∧ Rel x c y)
    (huniq : ∀ x ∈ S, ∀ x' ∈ S, ∀ c y, Rel x c y → Rel x' c y → x = x') :
    ∑ x ∈ S, f x ≤ (C.card / c0) * ∑ y ∈ T, g y := by
  classical
  have hex' : ∀ x : S, ∃ c ∈ C, ∃ y ∈ T, c0 * f x ≤ g y ∧ Rel x c y := fun x => hex x.1 x.2
  choose c hc y hy hfy hrel using hex'
  have hinj : Set.InjOn (fun x => (c x, y x)) (S.attach : Set S) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Subtype.ext (huniq a a.2 b b.2 (c a) (y a) (hrel a) (hab.1 ▸ hab.2 ▸ hrel b))
  have h1 : ∑ x ∈ S.attach, f x ≤ ∑ x ∈ S.attach, g (y x) / c0 :=
    sum_le_sum fun x _ => by rw [le_div_iff₀ hc0]; linarith [hfy x]
  have h2 : ∑ x ∈ S.attach, g (y x) = ∑ q ∈ S.attach.image (fun x => (c x, y x)), g q.2 := by
    rw [sum_image hinj]
  have h3 : ∑ q ∈ S.attach.image (fun x => (c x, y x)), g q.2 ≤ ∑ q ∈ C ×ˢ T, g q.2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨x, _, rfl⟩ := mem_image.1 hq
      exact mem_product.2 ⟨hc x, hy x⟩
    · intro q hq _
      exact hg _ (mem_product.1 hq).2
  have h4 : ∑ q ∈ C ×ˢ T, g q.2 = C.card * ∑ y ∈ T, g y := by
    rw [sum_product]; simp only [sum_const, nsmul_eq_mul]
  rw [← sum_attach S f]
  calc ∑ x ∈ S.attach, f x ≤ ∑ x ∈ S.attach, g (y x) / c0 := h1
    _ = (∑ x ∈ S.attach, g (y x)) / c0 := by rw [sum_div]
    _ ≤ (C.card * ∑ y ∈ T, g y) / c0 := by
        apply div_le_div_of_nonneg_right _ hc0.le; rw [h2, ← h4]; exact h3
    _ = (C.card / c0) * ∑ y ∈ T, g y := by ring

/-- `-log` lies below its chord on `[η, 1]`. -/
theorem neg_log_le_chord {η b : ℝ} (hη : 0 < η) (hη1 : η < 1) (hb : η ≤ b) (hb1 : b ≤ 1) :
    -Real.log b ≤ (1 - b) / (1 - η) * (-Real.log η) := by
  set t := (1 - b) / (1 - η) with ht
  have h1η : 0 < 1 - η := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1η.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one h1η]; linarith
  have hb' : t * η + (1 - t) * 1 = b := by
    rw [ht]; field_simp; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hη)
    (Set.mem_Ioi.2 one_pos) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
  rw [hb'] at hconc
  linarith

end

end Potts.Counting
