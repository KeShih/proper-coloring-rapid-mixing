import Proofs.EstKFull
import Proofs.EstIdeal
import Proofs.EstStage

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit
open Potts Potts.Sampling ColoringFiveQuarters Finset

/-!
# Est: transport of the target sampler to the archive's full-refresh chain

The target's ideal one-step law `stepD s γ x` (`Proofs/EstIdeal.lean`) on the sampler states
`chainStates s` is the archive's flag kernel `kfull` (`Proofs/EstKFull.lean`) on the graph
induced on the remainder, read through the label dictionary `toArc`:

* public names go to their rank in the sorted list of names (`rank`), the private label of a
  remainder site to the archive's blank of that site (`relabel`);
* edge factors are read on the ordered pair (`arcBeta`), blank activities are `blankWeight`.

Main results: `stepD_eq_kfull` (the identity of the two kernels), `refreshD_eq_pair` (the per
pair identity), `stageW_eq_weight` (the stage weights are the archive's weights) and the
dictionary facts `toArc_injOn`, `toArc_mem_states`, `toArc_surj`, `stepD_supp`.
-/

/-! ## The dictionary -/

/-- The remainder as a vertex type. -/
abbrev RV (s : Estimator.Setup) := {i : Fin s.g.n // i ∈ s.remainder}

/-- The graph induced on the remainder. -/
def arcG (s : Estimator.Setup) : SimpleGraph (RV s) := SimpleGraph.comap Subtype.val s.g.graph

/-- Edge factors from `γ`, read on the ordered pair. -/
def arcBeta (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) : Sym2 (RV s) → ℝ :=
  Sym2.lift ⟨fun i j => ((γ (min i.1 j.1) (max i.1 j.1) : ℚ) : ℝ), fun i j => by
    dsimp only
    rw [min_comm i.1, max_comm i.1]⟩

/-- Blank activities. -/
def arcLam (s : Estimator.Setup) : RV s → ℝ := fun _ => ((s.blankWeight : ℚ) : ℝ)

/-- The public palette bound. -/
def arcP (s : Estimator.Setup) : ℕ := s.names.card

/-- Rank of a public name. -/
def rank (s : Estimator.Setup) (c : ℕ) : ℕ := (s.names.sort (· ≤ ·)).idxOf c

/-- Public lists, as ranks. -/
def arcA (s : Estimator.Setup) (i : RV s) : Finset ℕ := (s.g.L i.1).image (rank s)

/-- Public names go to their rank, the private label of a remainder site to the archive's
blank. -/
def relabel (s : Estimator.Setup) (c : ℕ) : ℕ :=
  if c ∈ s.names then rank s c
  else if h : ∃ i : RV s, s.blank i.1 = c then arcP s + (Fintype.equivFin (RV s) h.choose).val
  else c

/-- A sampler state, read in the archive's labels. -/
def toArc (s : Estimator.Setup) (x : Fin s.g.n → ℕ) : RV s → ℕ := fun i => relabel s (x i.1)

/-! ## Labels -/

/-- Labels that can occur on a remainder site: public names and private labels. -/
def tr_Lab (s : Estimator.Setup) (c : ℕ) : Prop := c ∈ s.names ∨ ∃ i : RV s, s.blank i.1 = c

theorem tr_mem_names {s : Estimator.Setup} {c : ℕ} : c ∈ s.names ↔ ∃ i, c ∈ s.g.L i := by
  unfold Estimator.Setup.names
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem tr_blank_notMem_names (s : Estimator.Setup) (i : Fin s.g.n) : s.blank i ∉ s.names := by
  intro h
  obtain ⟨j, hj⟩ := tr_mem_names.mp h
  exact blank_notMem_L' s i j hj

theorem tr_rank_lt {s : Estimator.Setup} {c : ℕ} (hc : c ∈ s.names) : rank s c < arcP s := by
  have h := List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hc)
  rw [Finset.length_sort] at h
  exact h

theorem tr_rank_inj {s : Estimator.Setup} {c c' : ℕ} (hc : c ∈ s.names)
    (h : rank s c = rank s c') : c = c' :=
  (List.idxOf_inj ((Finset.mem_sort (· ≤ ·)).mpr hc)).mp h

theorem tr_relabel_name {s : Estimator.Setup} {c : ℕ} (hc : c ∈ s.names) :
    relabel s c = rank s c := by
  unfold relabel
  rw [if_pos hc]

theorem tr_relabel_blank (s : Estimator.Setup) (i : RV s) :
    relabel s (s.blank i.1) = arcP s + (Fintype.equivFin (RV s) i).val := by
  unfold relabel
  rw [if_neg (tr_blank_notMem_names s i.1)]
  have h : ∃ j : RV s, s.blank j.1 = s.blank i.1 := ⟨i, rfl⟩
  rw [dif_pos h]
  have e : h.choose = i := Subtype.ext (blank_injective s h.choose_spec)
  rw [e]

theorem tr_relabel_blank' (s : Estimator.Setup) (i : RV s) :
    relabel s (s.blank i.1) = Potts.blank (arcP s) i := tr_relabel_blank s i

theorem tr_relabel_lt {s : Estimator.Setup} {c : ℕ} (hc : tr_Lab s c) :
    relabel s c < arcP s + Fintype.card (RV s) := by
  rcases hc with hc | ⟨i, rfl⟩
  · rw [tr_relabel_name hc]
    have := tr_rank_lt hc
    omega
  · rw [tr_relabel_blank]
    have := (Fintype.equivFin (RV s) i).isLt
    omega

theorem tr_relabel_inj {s : Estimator.Setup} {c c' : ℕ} (hc : tr_Lab s c) (hc' : tr_Lab s c')
    (h : relabel s c = relabel s c') : c = c' := by
  rcases hc with hc | ⟨i, rfl⟩ <;> rcases hc' with hc' | ⟨j, rfl⟩
  · rw [tr_relabel_name hc, tr_relabel_name hc'] at h
    exact tr_rank_inj hc h
  · rw [tr_relabel_name hc, tr_relabel_blank] at h
    have := tr_rank_lt hc
    omega
  · rw [tr_relabel_name hc', tr_relabel_blank] at h
    have := tr_rank_lt hc'
    omega
  · rw [tr_relabel_blank, tr_relabel_blank] at h
    have e : i = j := (Fintype.equivFin (RV s)).injective (Fin.ext (by omega))
    rw [e]

theorem tr_mem_labels {s : Estimator.Setup} {c : ℕ} : c ∈ s.labels ↔ tr_Lab s c := by
  unfold Estimator.Setup.labels tr_Lab
  simp only [List.mem_append, Finset.mem_sort, List.mem_map]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.1, i.2, rfl⟩

/-- `exchange` is read as `Equiv.swap`. -/
theorem tr_relabel_exchange {s : Estimator.Setup} {c d w : ℕ} (hc : tr_Lab s c)
    (hd : tr_Lab s d) (hw : tr_Lab s w) :
    relabel s (exchange c d w) = Equiv.swap (relabel s c) (relabel s d) (relabel s w) := by
  unfold exchange
  by_cases h1 : w = c
  · subst h1
    rw [if_pos rfl, Equiv.swap_apply_left]
  · rw [if_neg h1]
    by_cases h2 : w = d
    · subst h2
      rw [if_pos rfl, Equiv.swap_apply_right]
    · rw [if_neg h2, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => h1 (tr_relabel_inj hw hc h)
      · exact fun h => h2 (tr_relabel_inj hw hd h)

/-! ## Sampler states -/

theorem tr_chain_mem {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (i : Fin s.g.n) (hi : i ∈ s.remainder) : x i = s.blank i ∨ x i ∈ s.g.L i := by
  unfold chainStates at hx
  have h := Fintype.mem_piFinset.mp hx i
  rw [if_pos hi] at h
  exact Finset.mem_insert.mp h

theorem tr_chain_out {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (i : Fin s.g.n) (hi : i ∉ s.remainder) : x i = s.blank i := by
  unfold chainStates at hx
  have h := Fintype.mem_piFinset.mp hx i
  rw [if_neg hi] at h
  exact Finset.mem_singleton.mp h

theorem tr_chain_lab {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (i : RV s) : tr_Lab s (x i.1) := by
  rcases tr_chain_mem hx i.1 i.2 with h | h
  · exact Or.inr ⟨i, h.symm⟩
  · exact Or.inl (tr_mem_names.mpr ⟨i.1, h⟩)

theorem tr_mem_chain {s : Estimator.Setup} {x : Fin s.g.n → ℕ}
    (hR : ∀ i ∈ s.remainder, x i = s.blank i ∨ x i ∈ s.g.L i)
    (hout : ∀ i ∉ s.remainder, x i = s.blank i) : x ∈ chainStates s := by
  unfold chainStates
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ s.remainder
  · rw [if_pos hi]
    exact Finset.mem_insert.mpr (hR i hi)
  · rw [if_neg hi]
    exact Finset.mem_singleton.mpr (hout i hi)

/-! ## Basic dictionary facts -/

theorem arcA_subset (s : Estimator.Setup) : ∀ i, arcA s i ⊆ Finset.range (arcP s) := by
  intro i c hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_range.mpr (tr_rank_lt (tr_mem_names.mpr ⟨i.1, hc'⟩))

theorem arcP_add_card_le (s : Estimator.Setup) : arcP s + Fintype.card (RV s) ≤ 2 ^ s.r := by
  have hc : Fintype.card (RV s) = s.h := by
    rw [Fintype.card_coe]
    rfl
  have hP : arcP s = s.g.Q := rfl
  rw [hc, hP]
  rcases Nat.eq_zero_or_pos (s.g.Q + s.h) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have h := st_le_two_pow_cLog ((s.g.Q : ℚ) + s.h) (by exact_mod_cast hpos)
    have h' : ((s.g.Q + s.h : ℕ) : ℚ) ≤ ((2 ^ s.r : ℕ) : ℚ) := by
      push_cast
      exact h
    exact_mod_cast h'

theorem toArc_injOn (s : Estimator.Setup) : Set.InjOn (toArc s) ↑(chainStates s) := by
  intro x hx y hy hxy
  funext i
  by_cases hi : i ∈ s.remainder
  · have h := congrFun hxy ⟨i, hi⟩
    exact tr_relabel_inj (tr_chain_lab hx ⟨i, hi⟩) (tr_chain_lab hy ⟨i, hi⟩) h
  · rw [tr_chain_out hx i hi, tr_chain_out hy i hi]

theorem toArc_mem_states {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) :
    toArc s x ∈ states (arcA s) (arcP s) := by
  unfold Potts.states
  refine Fintype.mem_piFinset.mpr fun i => ?_
  unfold fullList toArc
  rcases tr_chain_mem hx i.1 i.2 with h | h
  · rw [h, tr_relabel_blank']
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    rw [tr_relabel_name (tr_mem_names.mpr ⟨i.1, h⟩)]
    exact Finset.mem_image_of_mem _ h

theorem toArc_surj (s : Estimator.Setup) :
    ∀ z ∈ states (arcA s) (arcP s), ∃ x ∈ chainStates s, toArc s x = z := by
  intro z hz
  unfold Potts.states at hz
  have hz' := Fintype.mem_piFinset.mp hz
  let x : Fin s.g.n → ℕ := fun i => if h : i ∈ s.remainder then
      (if hc : ∃ c ∈ s.g.L i, rank s c = z ⟨i, h⟩ then hc.choose else s.blank i) else s.blank i
  refine ⟨x, tr_mem_chain (fun i hi => ?_) (fun i hi => ?_), ?_⟩
  · simp only [x, dif_pos hi]
    split_ifs with hc
    · exact Or.inr hc.choose_spec.1
    · exact Or.inl rfl
  · simp only [x, dif_neg hi]
  · funext v
    simp only [toArc, x, dif_pos v.2]
    split_ifs with hc
    · rw [tr_relabel_name (tr_mem_names.mpr ⟨v.1, hc.choose_spec.1⟩), hc.choose_spec.2]
    · have hv := hz' v
      unfold fullList at hv
      rcases Finset.mem_insert.mp hv with h | h
      · rw [tr_relabel_blank', h]
      · exfalso
        obtain ⟨c, hc1, hc2⟩ := Finset.mem_image.mp h
        exact hc ⟨c, hc1, hc2⟩

/-! ## Edges of the remainder -/

/-- An unordered pair of remainder sites, as an ordered pair of sites. -/
def tr_ord (s : Estimator.Setup) : Sym2 (RV s) → Fin s.g.n × Fin s.g.n :=
  Sym2.lift ⟨fun u v => (min u.1 v.1, max u.1 v.1), fun u v => by
    dsimp only
    rw [min_comm u.1, max_comm u.1]⟩

theorem tr_ord_mk (s : Estimator.Setup) (u v : RV s) :
    tr_ord s s(u, v) = (min u.1 v.1, max u.1 v.1) := rfl

theorem tr_mk_minmax {n : ℕ} (a b : Fin n) : s(min a b, max a b) = s(a, b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

theorem tr_map_ord (s : Estimator.Setup) (z : Sym2 (RV s)) :
    Sym2.map Subtype.val z = s((tr_ord s z).1, (tr_ord s z).2) := by
  refine Sym2.ind (fun u v => ?_) z
  rw [Sym2.map_mk, tr_ord_mk, tr_mk_minmax]

theorem tr_ord_inj (s : Estimator.Setup) : Function.Injective (tr_ord s) := by
  intro z z' h
  apply Sym2.map.injective Subtype.val_injective
  rw [tr_map_ord, tr_map_ord, h]

theorem tr_arcBeta_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (z : Sym2 (RV s)) :
    arcBeta s γ z = ((γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) := by
  refine Sym2.ind (fun u v => ?_) z
  rfl

theorem tr_mem_edgeFinset {s : Estimator.Setup} {u v : RV s} :
    s(u, v) ∈ (arcG s).edgeFinset ↔ s.g.graph.Adj u.1 v.1 := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact SimpleGraph.comap_adj

/-- The ordered pair of a pair of distinct sites `u`, `v`: a target edge when adjacent. -/
theorem tr_ord_mem_active {s : Estimator.Setup} {u v : RV s} (h : s.g.graph.Adj u.1 v.1) :
    tr_ord s s(u, v) ∈ s.g.activeEdges := by
  rw [tr_ord_mk, st_mem_active]
  have hne : u.1 ≠ v.1 := h.ne
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]
    exact ⟨hl, h⟩
  · rw [min_eq_right hl.le, max_eq_left hl.le]
    exact ⟨hl, h.symm⟩

/-- Both ends of `tr_ord s(u,v)` are `u.1` and `v.1`, in some order. -/
theorem tr_ord_cases (s : Estimator.Setup) (u v : RV s) :
    (tr_ord s s(u, v) = (u.1, v.1)) ∨ (tr_ord s s(u, v) = (v.1, u.1)) := by
  rw [tr_ord_mk]
  rcases le_total u.1 v.1 with h | h
  · left
    rw [min_eq_left h, max_eq_right h]
  · right
    rw [min_eq_right h, max_eq_left h]

/-- A target edge between remainder sites is the ordered pair of an unordered pair. -/
theorem tr_ord_of_active {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ s.g.activeEdges) (h1 : e.1 ∈ s.remainder) (h2 : e.2 ∈ s.remainder) :
    tr_ord s s(⟨e.1, h1⟩, ⟨e.2, h2⟩) = e := by
  have hl := (st_mem_active.mp he).1
  rw [tr_ord_mk]
  simp only
  rw [min_eq_left hl.le, max_eq_right hl.le]

/-! ## The stage weights -/

theorem tr_blanks_card {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) :
    (blanks (arcP s) (toArc s x)).card = (s.remainder.filter fun i => x i = s.blank i).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext i
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, blanks, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.2, ?_⟩
    rw [← tr_relabel_blank'] at hv
    exact tr_relabel_inj (tr_chain_lab hx v) (Or.inr ⟨v, rfl⟩) hv
  · rintro ⟨hi, h⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    simp only [toArc, h]
    exact tr_relabel_blank' s ⟨i, hi⟩

theorem tr_toArc_eq_iff {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (u v : RV s) : toArc s x u = toArc s x v ↔ x u.1 = x v.1 :=
  ⟨fun h => tr_relabel_inj (tr_chain_lab hx u) (tr_chain_lab hx v) h,
    fun h => by simp only [toArc, h]⟩

theorem tr_mem_mono {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (u v : RV s) :
    s(u, v) ∈ Potts.mono (arcG s) (toArc s x) ↔ s.g.graph.Adj u.1 v.1 ∧ x u.1 = x v.1 := by
  unfold Potts.mono
  rw [Finset.mem_filter, tr_mem_edgeFinset, Sym2.lift_mk, decide_eq_true_iff,
    tr_toArc_eq_iff hx]

theorem stageW_eq_weight (s : Estimator.Setup) (v : Fin s.g.n) (j : ℕ) {x : Fin s.g.n → ℕ}
    (hx : x ∈ chainStates s) :
    (stageW s v j x : ℝ) = weight (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s)
      (arcP s) (toArc s x) := by
  rw [weight_eq_potts _ _ _ _ _ (arcA_subset s),
    Potts.FlagAvg.potts_of_mem _ _ _ _ _ (toArc_mem_states hx)]
  unfold stageW arcLam
  push_cast
  rw [Finset.prod_const, tr_blanks_card hx]
  congr 1
  simp only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one]
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_nbij (tr_ord s) ?_ ?_ ?_ ?_
  · intro z hz
    induction z using Sym2.ind with
    | h u w =>
      rw [tr_mem_mono hx] at hz
      rw [Finset.mem_filter, pf_mem_onSet]
      refine ⟨⟨tr_ord_mem_active hz.1, ?_, ?_⟩, ?_⟩ <;>
        rcases tr_ord_cases s u w with h | h <;> rw [h]
      · exact u.2
      · exact w.2
      · exact w.2
      · exact u.2
      · exact hz.2
      · exact hz.2.symm
  · intro z _ z' _ h
    exact tr_ord_inj s h
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, pf_mem_onSet] at he
    obtain ⟨⟨hact, h1, h2⟩, hxe⟩ := he
    refine ⟨s(⟨e.1, h1⟩, ⟨e.2, h2⟩), ?_, tr_ord_of_active hact h1 h2⟩
    rw [Finset.mem_coe, tr_mem_mono hx]
    exact ⟨adj_of_mem_activeEdges hact, hxe⟩
  · intro z _
    rw [tr_arcBeta_eq]

/-! ## Expectations under finitely supported laws -/

/-- Expectation of `φ` under `D`. -/
def tr_E {α : Type} (D : FDist α) (φ : α → ℝ) : ℝ := ∑ a ∈ D.supp, D.w a * φ a

theorem tr_E_sub {α : Type} (D : FDist α) (φ : α → ℝ) {T : Finset α} (hT : D.supp ⊆ T) :
    tr_E D φ = ∑ a ∈ T, D.w a * φ a := by
  unfold tr_E
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [D.zero_of_notMem a ha, zero_mul]

theorem tr_w_bind {α β : Type} (D : FDist α) (f : α → FDist β) (b : β) :
    (D.bind f).w b = tr_E D (fun a => (f a).w b) := rfl

theorem tr_E_bind {α β : Type} (D : FDist α) (f : α → FDist β) (φ : β → ℝ) :
    tr_E (D.bind f) φ = tr_E D (fun a => tr_E (f a) φ) := by
  unfold tr_E
  change ∑ b ∈ D.supp.biUnion (fun a => (f a).supp), (∑ a ∈ D.supp, D.w a * (f a).w b) * φ b = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  have h : ∑ b ∈ (f a).supp, D.w a * ((f a).w b * φ b) =
      ∑ b ∈ D.supp.biUnion (fun a => (f a).supp), D.w a * ((f a).w b * φ b) := by
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun a => (f a).supp) ha) fun b _ hb => ?_
    rw [(f a).zero_of_notMem b hb, zero_mul, mul_zero]
  rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem tr_E_dirac {α : Type} (a : α) (φ : α → ℝ) : tr_E (FDist.dirac a) φ = φ a := by
  unfold tr_E
  change ∑ b ∈ ({a} : Finset α), (if b = a then (1:ℝ) else 0) * φ b = φ a
  rw [Finset.sum_singleton, if_pos rfl, one_mul]

theorem tr_E_bool (D : FDist Bool) (φ : Bool → ℝ) :
    tr_E D φ = D.w true * φ true + D.w false * φ false := by
  rw [tr_E_sub D φ (Finset.subset_univ _), Fintype.sum_bool]

theorem tr_w_dirac {α : Type} (a b : α) : (FDist.dirac a).w b = if b = a then 1 else 0 := rfl

/-! ## Product laws of subsets -/

/-- Product weight of the subset `U` of `s`, with coordinate laws `w i`. -/
def tr_bw {ι : Type*} [DecidableEq ι] (w : ι → Bool → ℝ) (s U : Finset ι) : ℝ :=
  ∏ i ∈ s, w i (decide (i ∈ U))

theorem tr_bw_insert_of_notMem {ι : Type*} [DecidableEq ι] (w : ι → Bool → ℝ) {s U : Finset ι}
    {a : ι} (ha : a ∉ s) (hU : a ∉ U) : tr_bw w (insert a s) U = w a false * tr_bw w s U := by
  unfold tr_bw
  rw [Finset.prod_insert ha, decide_eq_false hU]

theorem tr_bw_insert_insert {ι : Type*} [DecidableEq ι] (w : ι → Bool → ℝ) {s U : Finset ι}
    {a : ι} (ha : a ∉ s) : tr_bw w (insert a s) (insert a U) = w a true * tr_bw w s U := by
  unfold tr_bw
  rw [Finset.prod_insert ha, decide_eq_true (Finset.mem_insert_self a U)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ a := fun h => ha (h ▸ hi)
  simp only [Finset.mem_insert, hne, false_or]

/-- Marginalizing a product law on the coordinates outside `K`. -/
theorem tr_marg {ι : Type*} [DecidableEq ι] (w : ι → Bool → ℝ) (K : Finset ι) (s : Finset ι)
    (hw : ∀ i ∈ s, i ∉ K → w i true + w i false = 1) (g : Finset ι → ℝ) :
    ∑ U ∈ s.powerset, tr_bw w s U * g (U ∩ K) =
      ∑ W ∈ (s ∩ K).powerset, tr_bw w (s ∩ K) W * g W := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [tr_bw]
  | insert a s ha ih =>
    have hw' : ∀ i ∈ s, i ∉ K → w i true + w i false = 1 :=
      fun i hi hiK => hw i (Finset.mem_insert_of_mem hi) hiK
    rw [Finset.sum_powerset_insert ha]
    have e1 : ∑ U ∈ s.powerset, tr_bw w (insert a s) U * g (U ∩ K) =
        w a false * ∑ U ∈ s.powerset, tr_bw w s U * g (U ∩ K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [tr_bw_insert_of_notMem w ha haU]
      ring
    have e2 : ∑ U ∈ s.powerset, tr_bw w (insert a s) (insert a U) * g (insert a U ∩ K) =
        w a true * ∑ U ∈ s.powerset, tr_bw w s U * g (insert a U ∩ K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [tr_bw_insert_insert w ha]
      ring
    rw [e1, e2]
    by_cases haK : a ∈ K
    · have hins : ∀ U : Finset ι, insert a U ∩ K = insert a (U ∩ K) := fun U =>
        Finset.insert_inter_of_mem haK
      simp only [hins]
      have h2 := ih hw' (fun W => g (insert a W))
      rw [ih hw' g, h2]
      have has : a ∉ s ∩ K := fun h => ha (Finset.mem_inter.mp h).1
      rw [Finset.sum_powerset_insert has, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => has (Finset.mem_powerset.mp hU h)
        rw [tr_bw_insert_of_notMem w has haU]
        ring
      · refine Finset.sum_congr rfl fun U _ => ?_
        rw [tr_bw_insert_insert w has]
        ring
    · have hins : ∀ U : Finset ι, insert a U ∩ K = U ∩ K := fun U =>
        Finset.insert_inter_of_notMem haK
      simp only [hins]
      have h1 := hw a (Finset.mem_insert_self a s) haK
      rw [← add_mul, show w a false + w a true = 1 by linarith, one_mul, ih hw' g]

theorem tr_sum_bw {ι : Type*} [DecidableEq ι] (w : ι → Bool → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, w i true + w i false = 1) : ∑ U ∈ s.powerset, tr_bw w s U = 1 := by
  have h := tr_marg w ∅ s (fun i hi _ => hw i hi) (fun _ => 1)
  simp only [mul_one, Finset.inter_empty, Finset.powerset_empty, Finset.sum_singleton] at h
  rw [h]
  simp [tr_bw]

/-- Reindexing a product law along an injection. -/
theorem tr_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (K : Finset ι) (w : ι → Bool → ℝ) (w' : κ → Bool → ℝ)
    (hw : ∀ i ∈ K, w' (f i) = w i) (h : Finset κ → ℝ) :
    ∑ W ∈ K.powerset, tr_bw w K W * h (W.image f) =
      ∑ V ∈ (K.image f).powerset, tr_bw w' (K.image f) V * h V := by
  refine Finset.sum_nbij' (fun W => W.image f) (fun V => K.filter fun i => f i ∈ V) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hW))
  · intro V _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro W hW
    have hW' := Finset.mem_powerset.mp hW
    ext i
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, j, hj, hji⟩
      rw [← hf hji]
      exact hj
    · intro hi
      exact ⟨hW' hi, i, hi, rfl⟩
  · intro V hV
    have hV' := Finset.mem_powerset.mp hV
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact hi
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hV' hk)
      exact ⟨i, ⟨hi, hk⟩, rfl⟩
  · intro W _
    congr 1
    unfold tr_bw
    rw [Finset.prod_image (fun i _ j _ hij => hf hij)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hw i hi]
    by_cases hiW : i ∈ W
    · rw [decide_eq_true hiW, decide_eq_true ((hf.mem_finset_image).mpr hiW)]
    · rw [decide_eq_false hiW,
        decide_eq_false (fun h => hiW ((hf.mem_finset_image).mp h))]

/-- The law of `select` over a duplicate-free list. -/
theorem tr_E_filterM {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (P : α → FDist Bool)
    (φ : Finset α → ℝ) :
    tr_E (FDist.filterM l P) (fun ys => φ ys.toFinset) =
      ∑ U ∈ l.toFinset.powerset, tr_bw (fun i b => (P i).w b) l.toFinset U * φ U := by
  induction l generalizing φ with
  | nil =>
    change tr_E (FDist.dirac []) _ = _
    rw [tr_E_dirac]
    simp [tr_bw]
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hl).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hl).2
    have hx' : x ∉ xs.toFinset := fun h => hx (List.mem_toFinset.mp h)
    change tr_E ((P x).bind fun b => (FDist.filterM xs P).bind fun ys =>
      FDist.dirac (bif b then x :: ys else ys)) _ = _
    rw [tr_E_bind, tr_E_bool]
    simp only [tr_E_bind, tr_E_dirac, cond_true, cond_false, List.toFinset_cons]
    have h1 := ih hxs (fun U => φ (insert x U))
    rw [h1, ih hxs φ, Finset.sum_powerset_insert hx', Finset.mul_sum,
      Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun U hU => ?_
      have hxU : x ∉ U := fun h => hx' (Finset.mem_powerset.mp hU h)
      rw [tr_bw_insert_of_notMem _ hx' hxU]
      ring
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [tr_bw_insert_insert _ hx']
      ring

theorem tr_E_select {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (T : Finset α)
    (hT : ∀ a, a ∈ l ↔ a ∈ T) (P : α → FDist Bool) (φ : Finset α → ℝ) :
    tr_E (FDist.select l P) φ =
      ∑ U ∈ T.powerset, tr_bw (fun i b => (P i).w b) T U * φ U := by
  have e : l.toFinset = T := by
    ext a
    rw [List.mem_toFinset, hT]
  unfold FDist.select
  rw [tr_E_bind]
  simp only [tr_E_dirac]
  have hfin : ∀ (ys : List α) (i1 i2 : DecidableEq α),
      @List.toFinset α i1 ys = @List.toFinset α i2 ys := by
    intro ys i1 i2
    ext a
    simp only [List.mem_toFinset]
  rw [← e, ← tr_E_filterM l hl P φ]
  unfold tr_E
  refine Finset.sum_congr rfl fun ys _ => ?_
  exact congrArg (fun U => (FDist.filterM l P).w ys * φ U) (hfin ys _ _)

/-! ## Orientation coins -/

/-- The least vertex of `C` carries an orientation bit. -/
def tr_ocond {n : ℕ} (or : Finset (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∃ i ∈ C, i ∈ or ∧ ∀ j ∈ C, i ≤ j

/-- Each tree flips iff its least vertex has orientation bit true: averaged over the bits of
`Y`, every subfamily of a family of disjoint nonempty subsets of `Y` has the same weight. -/
theorem tr_orient {n : ℕ} (Y : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hG1 : ∀ C ∈ G, C.Nonempty) (hG2 : ∀ C ∈ G, C ⊆ Y)
    (hG3 : ∀ C ∈ G, ∀ C' ∈ G, ∀ i ∈ C, i ∈ C' → C = C') (Ψ : Finset (Finset (Fin n)) → ℝ) :
    ∑ or ∈ Y.powerset, tr_bw (fun _ _ => (1 : ℝ) / 2) Y or * Ψ (G.filter (tr_ocond or)) =
      ((1 : ℝ) / 2) ^ G.card * ∑ U ∈ G.powerset, Ψ U := by
  set M := Y.filter (fun i => ∃ C ∈ G, i ∈ C ∧ ∀ j ∈ C, i ≤ j) with hM
  -- minima are unique
  have huniq : ∀ C ∈ G, ∀ i ∈ M, i ∈ C → ∀ j ∈ C, i ≤ j := by
    intro C hC i hi hiC
    obtain ⟨_, C', hC', hiC', hmin⟩ := Finset.mem_filter.mp hi
    rw [hG3 C hC C' hC' i hiC hiC']
    exact hmin
  have hcond : ∀ (or : Finset (Fin n)), G.filter (tr_ocond or) = G.filter (tr_ocond (or ∩ M)) := by
    intro or
    refine Finset.filter_congr fun C hC => ?_
    constructor
    · rintro ⟨i, hiC, hior, hmin⟩
      refine ⟨i, hiC, Finset.mem_inter.mpr ⟨hior, ?_⟩, hmin⟩
      exact Finset.mem_filter.mpr ⟨hG2 C hC hiC, C, hC, hiC, hmin⟩
    · rintro ⟨i, hiC, hior, hmin⟩
      exact ⟨i, hiC, (Finset.mem_inter.mp hior).1, hmin⟩
  have hMY : Y ∩ M = M := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have step1 : ∑ or ∈ Y.powerset, tr_bw (fun _ _ => (1 : ℝ) / 2) Y or * Ψ (G.filter (tr_ocond or)) =
      ∑ W ∈ M.powerset, tr_bw (fun _ _ => (1 : ℝ) / 2) M W * Ψ (G.filter (tr_ocond W)) := by
    rw [Finset.sum_congr rfl fun or _ => by rw [hcond or]]
    have h := tr_marg (fun (_ : Fin n) (_ : Bool) => (1 : ℝ) / 2) M Y (fun _ _ _ => by norm_num)
      (fun W => Ψ (G.filter (tr_ocond W)))
    rw [hMY] at h
    exact h
  have hbw : ∀ W, tr_bw (fun (_ : Fin n) (_ : Bool) => (1 : ℝ) / 2) M W = ((1 : ℝ) / 2) ^ M.card := by
    intro W
    unfold tr_bw
    rw [Finset.prod_const]
  simp only [hbw] at step1
  rw [step1, ← Finset.mul_sum]
  -- the bijection between subsets of minima and subfamilies
  have hi : ∀ W ∈ M.powerset, G.filter (tr_ocond W) ∈ G.powerset := fun W _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hj : ∀ U ∈ G.powerset, M.filter (fun i => ∃ C ∈ U, i ∈ C) ∈ M.powerset := fun U _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hji : ∀ W ∈ M.powerset, M.filter (fun i => ∃ C ∈ G.filter (tr_ocond W), i ∈ C) = W := by
    intro W hW
    have hW' := Finset.mem_powerset.mp hW
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hiM, C, ⟨hC, i', hi'C, hi'W, hmin⟩, hiC⟩
      have h1 := huniq C hC i hiM hiC i' hi'C
      have h2 := hmin i hiC
      rw [le_antisymm h1 h2]
      exact hi'W
    · intro hiW
      have hiM := hW' hiW
      obtain ⟨_, C, hC, hiC, hmin⟩ := Finset.mem_filter.mp hiM
      exact ⟨hiM, C, ⟨hC, i, hiC, hiW, hmin⟩, hiC⟩
  have hij : ∀ U ∈ G.powerset, G.filter (tr_ocond (M.filter (fun i => ∃ C ∈ U, i ∈ C))) = U := by
    intro U hU
    have hU' := Finset.mem_powerset.mp hU
    ext C
    simp only [Finset.mem_filter, tr_ocond]
    constructor
    · rintro ⟨hC, i, hiC, ⟨_, C', hC', hiC'⟩, _⟩
      rw [hG3 C hC C' (hU' hC') i hiC hiC']
      exact hC'
    · intro hCU
      have hC := hU' hCU
      obtain ⟨i, hiC, hmin⟩ : ∃ i ∈ C, ∀ j ∈ C, i ≤ j :=
        ⟨C.min' (hG1 C hC), C.min'_mem _, fun j hj => C.min'_le j hj⟩
      exact ⟨hC, i, hiC, ⟨Finset.mem_filter.mpr ⟨hG2 C hC hiC, C, hC, hiC, hmin⟩, C, hCU, hiC⟩,
        hmin⟩
  have hcard : M.card = G.card := by
    have h : M.powerset.card = G.powerset.card :=
      Finset.card_nbij' (fun W => G.filter (tr_ocond W)) (fun U => M.filter (fun i => ∃ C ∈ U, i ∈ C))
        (fun W hW => hi W hW) (fun U hU => hj U hU) (fun W hW => hji W hW) (fun U hU => hij U hU)
    rw [Finset.card_powerset, Finset.card_powerset] at h
    exact Nat.pow_right_injective (le_refl 2) h
  rw [hcard]
  congr 1
  exact Finset.sum_nbij' (fun W => G.filter (tr_ocond W)) (fun U => M.filter (fun i => ∃ C ∈ U, i ∈ C))
    hi hj hji hij (fun _ _ => rfl)

/-- A sum of point masses over a family on which the map is injective. -/
theorem tr_sum_indicator {β γ : Type} (T : Finset β) (f : β → γ) (y : γ)
    (hf : ∀ U ∈ T, ∀ U' ∈ T, f U = f U' → U = U') :
    ∑ U ∈ T, (FDist.dirac (f U)).w y = if ∃ U ∈ T, f U = y then 1 else 0 := by
  simp only [tr_w_dirac]
  by_cases h : ∃ U ∈ T, f U = y
  · obtain ⟨U₀, hU₀, rfl⟩ := h
    rw [if_pos ⟨U₀, hU₀, rfl⟩]
    rw [Finset.sum_eq_single_of_mem U₀ hU₀]
    · rw [if_pos rfl]
    · intro U hU hne
      rw [if_neg]
      intro he
      exact hne (hf U hU U₀ hU₀ he.symm)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [if_neg]
    intro he
    exact h ⟨U, hU, he.symm⟩

theorem tr_mem_bind_supp {α β : Type} (D : FDist α) (f : α → FDist β) {b : β}
    (h : b ∈ (D.bind f).supp) : ∃ a ∈ D.supp, b ∈ (f a).supp :=
  Finset.mem_biUnion.mp h

theorem tr_mem_dirac_supp {α : Type} {a b : α} (h : b ∈ (FDist.dirac a).supp) : b = a :=
  Finset.mem_singleton.mp h

/-! ## Components -/

theorem tr_adj_symm {n : ℕ} {E : EdgeSet n} {i j : Fin n} (h : adjacent E i j) :
    adjacent E j i := Or.symm h

theorem tr_adj_onSet {n : ℕ} {E : EdgeSet n} {S : Finset (Fin n)} {i j : Fin n} :
    adjacent (onSet E S) i j ↔ adjacent E i j ∧ i ∈ S ∧ j ∈ S := by
  unfold adjacent
  rw [pf_mem_onSet, pf_mem_onSet]
  simp only
  tauto

theorem tr_rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem tr_comp_of_class {n : ℕ} {S : Finset (Fin n)} {E : EdgeSet n} {C : Finset (Fin n)}
    {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (hC : ∀ j, j ∈ C ↔ j ∈ S ∧ Relation.ReflTransGen (adjacent (onSet E S)) i₀ j) :
    C ⊆ S ∧ C.Nonempty ∧
      (∀ i ∈ C, ∀ j ∈ C, Relation.ReflTransGen (adjacent (onSet E C)) i j) ∧
      (∀ i ∈ C, ∀ j, adjacent (onSet E S) i j → j ∈ C) := by
  refine ⟨fun j hj => ((hC j).mp hj).1, ⟨i₀, (hC i₀).mpr ⟨hi₀, Relation.ReflTransGen.refl⟩⟩,
    ?_, ?_⟩
  · have key : ∀ j, Relation.ReflTransGen (adjacent (onSet E S)) i₀ j →
        Relation.ReflTransGen (adjacent (onSet E C)) i₀ j := by
      intro j hj
      induction hj with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hb hbc ih =>
        refine ih.tail ?_
        have h1 := tr_adj_onSet.mp hbc
        exact tr_adj_onSet.mpr ⟨h1.1, (hC b).mpr ⟨h1.2.1, hb⟩, (hC c).mpr ⟨h1.2.2, hb.tail hbc⟩⟩
    intro i hi j hj
    have hi' := key i ((hC i).mp hi).2
    have hj' := key j ((hC j).mp hj).2
    exact (tr_rtg_symm (fun _ _ h => tr_adj_symm h) hi').trans hj'
  · intro i hi j hij
    exact (hC j).mpr ⟨(tr_adj_onSet.mp hij).2.2, ((hC i).mp hi).2.tail hij⟩

theorem tr_mem_components {n : ℕ} {S : Finset (Fin n)} {E : EdgeSet n} {C : Finset (Fin n)} :
    C ∈ components S E ↔ C ⊆ S ∧ C.Nonempty ∧
      (∀ i ∈ C, ∀ j ∈ C, Relation.ReflTransGen (adjacent (onSet E C)) i j) ∧
      (∀ i ∈ C, ∀ j, adjacent (onSet E S) i j → j ∈ C) := by
  unfold components
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i₀, hi₀, rfl⟩
    exact tr_comp_of_class hi₀ (fun j => Finset.mem_filter)
  · rintro ⟨hCS, ⟨i₀, hi₀⟩, hconn, hclos⟩
    refine ⟨i₀, hCS hi₀, ?_⟩
    ext j
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hj⟩
      induction hj with
      | refl => exact hi₀
      | tail _ hbc ih => exact hclos _ ih _ hbc
    · intro hj
      refine ⟨hCS hj, ?_⟩
      have h := hconn i₀ hi₀ j hj
      clear hj
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        have h1 := tr_adj_onSet.mp hbc
        exact ih.tail (tr_adj_onSet.mpr ⟨h1.1, hCS h1.2.1, hCS h1.2.2⟩)

theorem tr_comp_sub {n : ℕ} {S : Finset (Fin n)} {E : EdgeSet n} {C C' : Finset (Fin n)}
    (hC : C ∈ components S E) (hC' : C' ∈ components S E) {i : Fin n} (hi : i ∈ C)
    (hi' : i ∈ C') : C ⊆ C' := by
  obtain ⟨hCS, _, hconn, _⟩ := tr_mem_components.mp hC
  obtain ⟨_, _, _, hclos'⟩ := tr_mem_components.mp hC'
  intro j hj
  have h := hconn i hi j hj
  clear hj
  induction h with
  | refl => exact hi'
  | tail _ hbc ih =>
    have h1 := tr_adj_onSet.mp hbc
    exact hclos' _ ih _ (tr_adj_onSet.mpr ⟨h1.1, hCS h1.2.1, hCS h1.2.2⟩)

theorem tr_comp_eq {n : ℕ} {S : Finset (Fin n)} {E : EdgeSet n} {C C' : Finset (Fin n)}
    (hC : C ∈ components S E) (hC' : C' ∈ components S E) {i : Fin n} (hi : i ∈ C)
    (hi' : i ∈ C') : C = C' :=
  Finset.Subset.antisymm (tr_comp_sub hC hC' hi hi') (tr_comp_sub hC' hC hi' hi)

/-! ## The refresh of the target: trees and flips -/

theorem tr_mem_eligible {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {c d : ℕ} {i : Fin s.g.n} :
    i ∈ s.eligible x c d ↔ i ∈ s.remainder ∧ (x i = c ∨ x i = d) := by
  unfold Estimator.Setup.eligible
  rw [Finset.mem_filter]

/-- The flaggable edges of a refresh: the target edges between eligible sites with distinct
labels. -/
def tr_Ed (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : EdgeSet s.g.n :=
  (onSet s.g.activeEdges (s.eligible x c d)).filter fun e => x e.1 ≠ x e.2

theorem tr_mem_Ed {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {c d : ℕ}
    {e : Fin s.g.n × Fin s.g.n} :
    e ∈ tr_Ed s x c d ↔ e ∈ s.g.activeEdges ∧ e.1 ∈ s.eligible x c d ∧
      e.2 ∈ s.eligible x c d ∧ x e.1 ≠ x e.2 := by
  unfold tr_Ed
  rw [Finset.mem_filter, pf_mem_onSet]
  tauto

/-- Every site of `C` accepts the exchanged label. -/
def tr_acc (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) (en C : Finset (Fin s.g.n)) :
    Prop :=
  ∀ i ∈ C, exchange c d (x i) ∈ s.g.L i ∨ (exchange c d (x i) = s.blank i ∧ i ∈ en)

/-- The target's refreshable trees, for the enabled blanks `en` and imposed edges `im`. -/
def tr_GT (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) (en : Finset (Fin s.g.n))
    (im : EdgeSet s.g.n) : Finset (Finset (Fin s.g.n)) :=
  (components (s.eligible x c d) im).filter fun C =>
    (onSet im C).card + 1 = C.card ∧ tr_acc s x c d en C

/-- Exchange the two labels on every member of `U`. -/
def tr_flipT {n : ℕ} (x : Fin n → ℕ) (c d : ℕ) (U : Finset (Finset (Fin n))) : Fin n → ℕ :=
  fun i => if ∃ C ∈ U, i ∈ C then exchange c d (x i) else x i

/-- The law of the refresh for given flags, after averaging the orientation bits. -/
def tr_Phi (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) (y : Fin s.g.n → ℕ)
    (en : Finset (Fin s.g.n)) (im : EdgeSet s.g.n) : ℝ :=
  if ∃ U ⊆ tr_GT s x c d en im, tr_flipT x c d U = y then
    1 / 2 ^ (tr_GT s x c d en im).card else 0

theorem tr_GT_spec {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {c d : ℕ}
    {en : Finset (Fin s.g.n)} {im : EdgeSet s.g.n} {C : Finset (Fin s.g.n)}
    (hC : C ∈ tr_GT s x c d en im) :
    C ∈ components (s.eligible x c d) im ∧ C ⊆ s.eligible x c d ∧ C.Nonempty ∧
      tr_acc s x c d en C := by
  obtain ⟨hcomp, _, hacc⟩ := Finset.mem_filter.mp hC
  obtain ⟨hsub, hne, _, _⟩ := tr_mem_components.mp hcomp
  exact ⟨hcomp, hsub, hne, hacc⟩

theorem tr_GT_eq {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {c d : ℕ}
    {en : Finset (Fin s.g.n)} {im : EdgeSet s.g.n} {C C' : Finset (Fin s.g.n)}
    (hC : C ∈ tr_GT s x c d en im) (hC' : C' ∈ tr_GT s x c d en im) {i : Fin s.g.n}
    (hi : i ∈ C) (hi' : i ∈ C') : C = C' :=
  tr_comp_eq (tr_GT_spec hC).1 (tr_GT_spec hC').1 hi hi'

theorem tr_exchange_ne {c d w : ℕ} (hcd : c ≠ d) (hw : w = c ∨ w = d) : exchange c d w ≠ w := by
  unfold exchange
  rcases hw with rfl | rfl
  · rw [if_pos rfl]
    exact Ne.symm hcd
  · rw [if_neg (Ne.symm hcd), if_pos rfl]
    exact hcd

theorem tr_flipT_of_mem {n : ℕ} {x : Fin n → ℕ} {c d : ℕ} {U : Finset (Finset (Fin n))}
    {i : Fin n} (h : ∃ C ∈ U, i ∈ C) : tr_flipT x c d U i = exchange c d (x i) := by
  unfold tr_flipT
  rw [if_pos h]

theorem tr_flipT_of_not {n : ℕ} {x : Fin n → ℕ} {c d : ℕ} {U : Finset (Finset (Fin n))}
    {i : Fin n} (h : ¬ ∃ C ∈ U, i ∈ C) : tr_flipT x c d U i = x i := by
  unfold tr_flipT
  rw [if_neg h]

theorem tr_flipT_inj {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {c d : ℕ} (hcd : c ≠ d)
    {en : Finset (Fin s.g.n)} {im : EdgeSet s.g.n} {U U' : Finset (Finset (Fin s.g.n))}
    (hU : U ⊆ tr_GT s x c d en im) (hU' : U' ⊆ tr_GT s x c d en im)
    (h : tr_flipT x c d U = tr_flipT x c d U') : U = U' := by
  have key : ∀ U U' : Finset (Finset (Fin s.g.n)), U ⊆ tr_GT s x c d en im →
      U' ⊆ tr_GT s x c d en im → tr_flipT x c d U = tr_flipT x c d U' → U ⊆ U' := by
    intro U U' hU hU' h C hC
    obtain ⟨_, hsub, ⟨i, hi⟩, _⟩ := tr_GT_spec (hU hC)
    by_contra hC'
    have e := congrFun h i
    rw [tr_flipT_of_mem ⟨C, hC, hi⟩] at e
    have hnot : ¬ ∃ C' ∈ U', i ∈ C' := by
      rintro ⟨C', hC'U, hiC'⟩
      exact hC' (tr_GT_eq (hU hC) (hU' hC'U) hi hiC' ▸ hC'U)
    rw [tr_flipT_of_not hnot] at e
    exact tr_exchange_ne hcd (tr_mem_eligible.mp (hsub hi)).2 e
  exact Finset.Subset.antisymm (key U U' hU hU' h) (key U' U hU' hU h.symm)

theorem tr_flipT_mem {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {c d : ℕ} {en : Finset (Fin s.g.n)} {im : EdgeSet s.g.n} {U : Finset (Finset (Fin s.g.n))}
    (hU : U ⊆ tr_GT s x c d en im) : tr_flipT x c d U ∈ chainStates s := by
  refine tr_mem_chain (fun i hi => ?_) (fun i hi => ?_)
  · by_cases h : ∃ C ∈ U, i ∈ C
    · rw [tr_flipT_of_mem h]
      obtain ⟨C, hC, hiC⟩ := h
      rcases (tr_GT_spec (hU hC)).2.2.2 i hiC with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1.1
    · rw [tr_flipT_of_not h]
      exact tr_chain_mem hx i hi
  · have h : ¬ ∃ C ∈ U, i ∈ C := by
      rintro ⟨C, hC, hiC⟩
      exact hi (tr_mem_eligible.mp ((tr_GT_spec (hU hC)).2.1 hiC)).1
    rw [tr_flipT_of_not h]
    exact tr_chain_out hx i hi

theorem tr_mem_flipSet (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ)
    (en or : Finset (Fin s.g.n)) (im : EdgeSet s.g.n) (i : Fin s.g.n) :
    i ∈ s.flipSet x c d en or im ↔
      ∃ C ∈ (tr_GT s x c d en im).filter (tr_ocond or), i ∈ C := by
  unfold Estimator.Setup.flipSet tr_GT tr_acc tr_ocond
  simp only [Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨C, ⟨hC, h1, h2, h3⟩, hi⟩
    exact ⟨C, ⟨⟨hC, h1, h2⟩, h3⟩, hi⟩
  · rintro ⟨C, ⟨⟨hC, h1, h2⟩, h3⟩, hi⟩
    exact ⟨C, ⟨hC, h1, h2, h3⟩, hi⟩

theorem tr_res_eq (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ)
    (en or : Finset (Fin s.g.n)) (im : EdgeSet s.g.n) :
    (fun i => if i ∈ s.flipSet x c d en or im then exchange c d (x i) else x i) =
      tr_flipT x c d ((tr_GT s x c d en im).filter (tr_ocond or)) := by
  funext i
  unfold tr_flipT
  have h := tr_mem_flipSet s x c d en or im i
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

/-- The orientation average of one refresh, for fixed flags. -/
theorem tr_orient_refresh (s : Estimator.Setup) (x : Fin s.g.n → ℕ) {c d : ℕ} (hcd : c ≠ d)
    (en : Finset (Fin s.g.n)) (im : EdgeSet s.g.n) (y : Fin s.g.n → ℕ) :
    tr_E (FDist.select ((s.eligible x c d).sort (· ≤ ·)) (fun _ => FDist.coin))
        (fun or => (FDist.dirac (fun i => if i ∈ s.flipSet x c d en or im
          then exchange c d (x i) else x i)).w y) =
      tr_Phi s x c d y en im := by
  rw [tr_E_select _ (Finset.sort_nodup _ _) (s.eligible x c d) (fun a => Finset.mem_sort _)]
  have hcoin : (fun (_ : Fin s.g.n) (b : Bool) => FDist.coin.w b) =
      fun _ _ => (1 : ℝ) / 2 := rfl
  rw [hcoin]
  simp only [tr_res_eq]
  rw [tr_orient (s.eligible x c d) (tr_GT s x c d en im) (fun C hC => (tr_GT_spec hC).2.2.1)
    (fun C hC => (tr_GT_spec hC).2.1) (fun C hC C' hC' i hi hi' => tr_GT_eq hC hC' hi hi')
    (fun U => (FDist.dirac (tr_flipT x c d U)).w y)]
  rw [tr_sum_indicator _ _ _ (fun U hU U' hU' h => tr_flipT_inj hcd (Finset.mem_powerset.mp hU)
    (Finset.mem_powerset.mp hU') h)]
  unfold tr_Phi
  have hex : (∃ U ∈ (tr_GT s x c d en im).powerset, tr_flipT x c d U = y) ↔
      ∃ U ⊆ tr_GT s x c d en im, tr_flipT x c d U = y := by
    simp only [Finset.mem_powerset]
  by_cases h : ∃ U ⊆ tr_GT s x c d en im, tr_flipT x c d U = y
  · rw [if_pos (hex.mpr h), if_pos h, mul_one, one_div_pow]
  · rw [if_neg (fun h' => h (hex.mp h')), if_neg h, mul_zero]

/-- The weight of the enabled-blank flags. -/
def tr_wEn (s : Estimator.Setup) (x : Fin s.g.n → ℕ) : Fin s.g.n → Bool → ℝ :=
  fun i b => (if x i = s.blank i then FDist.dirac true
    else FDist.bern ((s.blankWeight : ℚ) : ℝ)).w b

/-- The weight of the imposed-edge flags. -/
def tr_wIm (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) :
    Fin s.g.n × Fin s.g.n → Bool → ℝ :=
  fun e b => (FDist.bern ((1 - γ e.1 e.2 : ℚ) : ℝ)).w b

/-- The target's refresh, as an average of `tr_Phi` over the flags. -/
theorem tr_refreshD_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) {c d : ℕ} (hcd : c ≠ d) (y : Fin s.g.n → ℕ) :
    (refreshD s γ x c d).w y =
      ∑ en ∈ (s.eligible x c d).powerset, tr_bw (tr_wEn s x) (s.eligible x c d) en *
        ∑ im ∈ (tr_Ed s x c d).powerset, tr_bw (tr_wIm s γ) (tr_Ed s x c d) im *
          tr_Phi s x c d y en im := by
  rw [id_refreshD_eq, if_neg hcd, tr_w_bind,
    tr_E_select _ (Finset.sort_nodup _ _) (s.eligible x c d) (fun a => Finset.mem_sort _)]
  refine Finset.sum_congr rfl fun en _ => ?_
  refine congrArg₂ (· * ·) rfl ?_
  rw [show ((onSet s.g.activeEdges (s.eligible x c d)).filter fun e => x e.1 ≠ x e.2) =
    tr_Ed s x c d from rfl]
  rw [tr_w_bind,
    tr_E_select _ (Finset.sort_nodup _ _) (tr_Ed s x c d) (fun a => Finset.mem_sort _)]
  refine Finset.sum_congr rfl fun im _ => ?_
  refine congrArg₂ (· * ·) rfl ?_
  rw [tr_w_bind]
  exact tr_orient_refresh s x hcd en im y

theorem tr_refreshD_supp (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (c d : ℕ) :
    ∀ y ∈ (refreshD s γ x c d).supp, y ∈ chainStates s := by
  intro y hy
  rw [id_refreshD_eq] at hy
  split_ifs at hy with hcd
  · rw [tr_mem_dirac_supp hy]
    exact hx
  · obtain ⟨en, _, hy⟩ := tr_mem_bind_supp _ _ hy
    obtain ⟨im, _, hy⟩ := tr_mem_bind_supp _ _ hy
    obtain ⟨or, _, hy⟩ := tr_mem_bind_supp _ _ hy
    rw [tr_mem_dirac_supp hy, tr_res_eq]
    exact tr_flipT_mem hx (Finset.filter_subset _ _)

/-! ## The archive's side of one refresh -/

/-- The eligible sites, as remainder sites. -/
def tr_Yv (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : Finset (RV s) :=
  Finset.univ.filter fun v => v.1 ∈ s.eligible x c d

/-- The flaggable edges, as unordered pairs of remainder sites. -/
def tr_Ev (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : Finset (Sym2 (RV s)) :=
  Finset.univ.filter fun z => tr_ord s z ∈ tr_Ed s x c d

/-- A set of sites, as a set of remainder sites. -/
def tr_dn (s : Estimator.Setup) (C : Finset (Fin s.g.n)) : Finset (RV s) :=
  Finset.univ.filter fun v => v.1 ∈ C

theorem tr_dn_image (s : Estimator.Setup) (dd : Finset (RV s)) :
    tr_dn s (dd.image Subtype.val) = dd := by
  ext v
  simp only [tr_dn, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.val_injective.mem_finset_image]

theorem tr_image_dn (s : Estimator.Setup) {C : Finset (Fin s.g.n)} (hC : C ⊆ s.remainder) :
    (tr_dn s C).image Subtype.val = C := by
  ext i
  simp only [tr_dn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hi
    exact ⟨⟨i, hC hi⟩, hi, rfl⟩

theorem tr_eligible_sub (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) :
    s.eligible x c d ⊆ s.remainder := fun _ hi => (tr_mem_eligible.mp hi).1

theorem tr_Yv_image (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) :
    (tr_Yv s x c d).image Subtype.val = s.eligible x c d :=
  tr_image_dn s (tr_eligible_sub s x c d)

theorem tr_Ev_image (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) :
    (tr_Ev s x c d).image (tr_ord s) = tr_Ed s x c d := by
  ext e
  simp only [Finset.mem_image, tr_Ev, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro he
    obtain ⟨hact, h1, h2, _⟩ := tr_mem_Ed.mp he
    have h1' := tr_eligible_sub s x c d h1
    have h2' := tr_eligible_sub s x c d h2
    refine ⟨s(⟨e.1, h1'⟩, ⟨e.2, h2'⟩), ?_, tr_ord_of_active hact h1' h2'⟩
    rw [tr_ord_of_active hact h1' h2']
    exact he

theorem tr_Ev_spec {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) {c d : ℕ}
    {z : Sym2 (RV s)} (hz : z ∈ tr_Ev s x c d) :
    z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x) := by
  induction z using Sym2.ind with
  | h u v =>
    obtain ⟨hact, -, -, hne⟩ := tr_mem_Ed.mp (Finset.mem_filter.mp hz).2
    have hadj := adj_of_mem_activeEdges hact
    have hadj' : s.g.graph.Adj u.1 v.1 ∧ x u.1 ≠ x v.1 := by
      rcases tr_ord_cases s u v with e | e <;> rw [e] at hadj hne
      · exact ⟨hadj, hne⟩
      · exact ⟨hadj.symm, Ne.symm hne⟩
    rw [tr_mem_edgeFinset, tr_mem_mono hx]
    exact ⟨hadj'.1, fun h => hadj'.2 h.2⟩

theorem tr_mem_blanks {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (v : RV s) : v ∈ blanks (arcP s) (toArc s x) ↔ x v.1 = s.blank v.1 := by
  unfold blanks
  rw [Finset.mem_filter, ← tr_relabel_blank']
  simp only [Finset.mem_univ, true_and, toArc]
  exact ⟨fun h => tr_relabel_inj (tr_chain_lab hx v) (Or.inr ⟨v, rfl⟩) h, fun h => by rw [h]⟩

/-! ### Labels and lists -/

theorem tr_K1 {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) {c d : ℕ}
    (hc : tr_Lab s c) (hd : tr_Lab s d) (v : RV s) :
    (toArc s x v = relabel s c ∨ toArc s x v = relabel s d) ↔ v.1 ∈ s.eligible x c d := by
  rw [tr_mem_eligible]
  have hv := tr_chain_lab hx v
  constructor
  · rintro (h | h)
    · exact ⟨v.2, Or.inl (tr_relabel_inj hv hc h)⟩
    · exact ⟨v.2, Or.inr (tr_relabel_inj hv hd h)⟩
  · rintro ⟨_, h | h⟩
    · left
      simp only [toArc, h]
    · right
      simp only [toArc, h]

theorem tr_mem_arcA {s : Estimator.Setup} {v : RV s} {z : ℕ} (hz : tr_Lab s z) :
    relabel s z ∈ arcA s v ↔ z ∈ s.g.L v.1 := by
  unfold arcA
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c', hc', he⟩
    have hn : c' ∈ s.names := tr_mem_names.mpr ⟨v.1, hc'⟩
    rw [← tr_relabel_name hn] at he
    rw [← tr_relabel_inj (Or.inl hn) hz he]
    exact hc'
  · intro h
    have hn : z ∈ s.names := tr_mem_names.mpr ⟨v.1, h⟩
    exact ⟨z, h, (tr_relabel_name hn).symm⟩

theorem tr_mem_flagList {s : Estimator.Setup} {D : Finset (RV s)} {v : RV s} {z : ℕ}
    (hz : tr_Lab s z) :
    relabel s z ∈ flagList (arcA s) (arcP s) D v ↔
      z ∈ s.g.L v.1 ∨ (z = s.blank v.1 ∧ v ∈ D) := by
  have hb : relabel s z = Potts.blank (arcP s) v ↔ z = s.blank v.1 := by
    rw [← tr_relabel_blank']
    exact ⟨fun h => tr_relabel_inj hz (Or.inr ⟨v, rfl⟩) h, fun h => by rw [h]⟩
  unfold flagList
  split_ifs with hD
  · unfold fullList
    rw [Finset.mem_insert, hb, tr_mem_arcA hz]
    tauto
  · rw [tr_mem_arcA hz]
    tauto

theorem tr_cur_mem {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {D : Finset (RV s)} (h2 : ∀ v : RV s, x v.1 = s.blank v.1 → v ∈ D) (v : RV s) :
    relabel s (x v.1) ∈ flagList (arcA s) (arcP s) D v := by
  rw [tr_mem_flagList (tr_chain_lab hx v)]
  rcases tr_chain_mem hx v.1 v.2 with h | h
  · exact Or.inr ⟨h, h2 v h⟩
  · exact Or.inl h

theorem tr_K2 {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) {c d : ℕ}
    (hc : tr_Lab s c) (hd : tr_Lab s d) (hcd : c ≠ d) {D : Finset (RV s)}
    (h2 : ∀ v : RV s, x v.1 = s.blank v.1 → v ∈ D) (v : RV s)
    (hv : v.1 ∈ s.eligible x c d) :
    (relabel s c ∈ flagList (arcA s) (arcP s) D v ∧
        relabel s d ∈ flagList (arcA s) (arcP s) D v) ↔
      (exchange c d (x v.1) ∈ s.g.L v.1 ∨ (exchange c d (x v.1) = s.blank v.1 ∧ v ∈ D)) := by
  have hcur := tr_cur_mem hx h2 v
  rcases (tr_mem_eligible.mp hv).2 with h | h
  · have hex : exchange c d (x v.1) = d := by
      unfold exchange
      rw [if_pos h]
    rw [hex, ← tr_mem_flagList hd]
    rw [h] at hcur
    exact ⟨fun h' => h'.2, fun h' => ⟨hcur, h'⟩⟩
  · have hne : x v.1 ≠ c := by
      rw [h]
      exact Ne.symm hcd
    have hex : exchange c d (x v.1) = c := by
      unfold exchange
      rw [if_neg hne, if_pos h]
    rw [hex, ← tr_mem_flagList hc]
    rw [h] at hcur
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hcur⟩⟩

/-! ### Hard adjacency -/

theorem tr_K3 {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) {c d : ℕ}
    {S : Finset (Sym2 (RV s))}
    (h1 : ∀ z ∈ S, z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x))
    {u v : RV s} (hu : u.1 ∈ s.eligible x c d) (hv : v.1 ∈ s.eligible x c d) :
    (Potts.hard S).Adj u v ↔ adjacent ((S ∩ tr_Ev s x c d).image (tr_ord s)) u.1 v.1 := by
  rw [Potts.hard_adj]
  constructor
  · rintro ⟨hS, _⟩
    obtain ⟨hE, hM⟩ := h1 _ hS
    rw [tr_mem_edgeFinset] at hE
    rw [tr_mem_mono hx] at hM
    have hxne : x u.1 ≠ x v.1 := fun h => hM ⟨hE, h⟩
    have hEv : s(u, v) ∈ tr_Ev s x c d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tr_mem_Ed.mpr ⟨tr_ord_mem_active hE, ?_⟩⟩
      rcases tr_ord_cases s u v with e | e <;> rw [e]
      · exact ⟨hu, hv, hxne⟩
      · exact ⟨hv, hu, Ne.symm hxne⟩
    have hmem : tr_ord s s(u, v) ∈ (S ∩ tr_Ev s x c d).image (tr_ord s) :=
      Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hS, hEv⟩)
    unfold adjacent
    rcases tr_ord_cases s u v with e | e <;> rw [e] at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem
  · intro h
    have key : ∀ a b : RV s, (a.1, b.1) ∈ (S ∩ tr_Ev s x c d).image (tr_ord s) →
        s(a, b) ∈ S ∧ a ≠ b := by
      intro a b hab
      obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hab
      have hzE := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      rw [hze] at hzE
      have hlt : a.1 < b.1 := (st_mem_active.mp (tr_mem_Ed.mp hzE).1).1
      have hab' : tr_ord s s(a, b) = (a.1, b.1) := by
        rw [tr_ord_mk, min_eq_left hlt.le, max_eq_right hlt.le]
      have hz' : z = s(a, b) := tr_ord_inj s (hze.trans hab'.symm)
      refine ⟨hz' ▸ (Finset.mem_inter.mp hz).1, fun e => ?_⟩
      rw [e] at hlt
      exact lt_irrefl _ hlt
    rcases h with h | h
    · exact key u v h
    · obtain ⟨hS, hne⟩ := key v u h
      refine ⟨?_, Ne.symm hne⟩
      rw [Sym2.eq_swap]
      exact hS

/-! ### Trees as induced subgraphs -/

/-- An unordered pair of points, as the ordered pair of their images. -/
def tr_ordG {T : Type*} {n : ℕ} (g : T → Fin n) : Sym2 T → Fin n × Fin n :=
  Sym2.lift ⟨fun u v => (min (g u) (g v), max (g u) (g v)), fun u v => by
    dsimp only
    rw [min_comm (g u), max_comm (g u)]⟩

theorem tr_ordG_mk {T : Type*} {n : ℕ} (g : T → Fin n) (u v : T) :
    tr_ordG g s(u, v) = (min (g u) (g v), max (g u) (g v)) := rfl

theorem tr_ordG_inj {T : Type*} {n : ℕ} {g : T → Fin n} (hg : Function.Injective g) :
    Function.Injective (tr_ordG g) := by
  have hm : ∀ z, Sym2.map g z = s((tr_ordG g z).1, (tr_ordG g z).2) := by
    intro z
    refine Sym2.ind (fun u v => ?_) z
    rw [Sym2.map_mk, tr_ordG_mk, tr_mk_minmax]
  intro z z' h
  apply Sym2.map.injective hg
  rw [hm, hm, h]

/-- The induced subgraph on `dd` is a tree iff the image of `dd` is connected under the
transported edges and has one more vertex than edges. -/
theorem tr_isTree_iff {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} (H : SimpleGraph W)
    (f : W → Fin n) (hf : Function.Injective f) (dd : Finset W) (im : EdgeSet n)
    (him : ∀ e ∈ im, e.1 < e.2)
    (hadj : ∀ u ∈ dd, ∀ v ∈ dd, H.Adj u v ↔ adjacent im (f u) (f v)) :
    (H.induce (dd : Set W)).IsTree ↔ (dd.image f).Nonempty ∧
      (∀ i ∈ dd.image f, ∀ j ∈ dd.image f,
        Relation.ReflTransGen (adjacent (onSet im (dd.image f))) i j) ∧
      (onSet im (dd.image f)).card + 1 = (dd.image f).card := by
  set C := dd.image f with hC
  have hCcard : C.card = dd.card := Finset.card_image_of_injective dd hf
  have hiadj : ∀ u v : (dd : Set W), (H.induce (dd : Set W)).Adj u v ↔
      adjacent (onSet im C) (f u.1) (f v.1) := by
    intro u v
    rw [SimpleGraph.induce_adj, hadj u.1 u.2 v.1 v.2, tr_adj_onSet]
    constructor
    · intro h
      exact ⟨h, Finset.mem_image_of_mem f u.2, Finset.mem_image_of_mem f v.2⟩
    · intro h
      exact h.1
  have hlift : ∀ i ∈ C, ∃ u : (dd : Set W), f u.1 = i := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨⟨u, hu⟩, rfl⟩
  have hfu : ∀ u : (dd : Set W), f u.1 ∈ C := fun u => Finset.mem_image_of_mem f u.2
  have hedge : Nat.card (H.induce (dd : Set W)).edgeSet = (onSet im C).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun z _ => tr_ordG (fun u : (dd : Set W) => f u.1) z) ?_ ?_ ?_
    · intro z hz
      induction z using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet, hiadj] at hz
        rw [Finset.mem_coe, tr_ordG_mk]
        rcases hz with h | h
        · have hlt : f u.1 < f v.1 := him _ ((pf_mem_onSet _ _ _).mp h).1
          rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact h
        · have hlt : f v.1 < f u.1 := him _ ((pf_mem_onSet _ _ _).mp h).1
          rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact h
    · intro z z' _ _ h
      exact tr_ordG_inj (fun a b hab => Subtype.ext (hf hab)) h
    · intro e he
      rw [Finset.mem_coe, pf_mem_onSet] at he
      obtain ⟨hei, he1, he2⟩ := he
      obtain ⟨u, hu⟩ := hlift _ he1
      obtain ⟨v, hv⟩ := hlift _ he2
      refine ⟨s(u, v), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, hiadj, hu, hv]
        exact Or.inl ((pf_mem_onSet _ _ _).mpr ⟨hei, he1, he2⟩)
      · have hlt : e.1 < e.2 := him e hei
        rw [tr_ordG_mk, hu, hv, min_eq_left hlt.le, max_eq_right hlt.le]
  have hvert : Nat.card (dd : Set W) = C.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hCcard]
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.connected_iff, hedge, hvert]
  have key1 : ∀ a b : (dd : Set W), Relation.ReflTransGen (H.induce (dd : Set W)).Adj a b →
      Relation.ReflTransGen (adjacent (onSet im C)) (f a.1) (f b.1) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ((hiadj _ _).mp hbc)
  have key2 : ∀ u : (dd : Set W), ∀ k,
      Relation.ReflTransGen (adjacent (onSet im C)) (f u.1) k →
      ∀ t : (dd : Set W), f t.1 = k → Relation.ReflTransGen (H.induce (dd : Set W)).Adj u t := by
    intro u k hk
    induction hk with
    | refl =>
      intro t ht
      have e : t = u := Subtype.ext (hf ht)
      rw [e]
    | @tail b k' hb hbk ih =>
      intro t ht
      have hbC : b ∈ C := (tr_adj_onSet.mp hbk).2.1
      obtain ⟨t', ht'⟩ := hlift b hbC
      refine (ih t' ht').tail ((hiadj t' t).mpr ?_)
      rw [ht', ht]
      exact hbk
  constructor
  · rintro ⟨⟨hpre, hne⟩, hcard⟩
    refine ⟨?_, ?_, hcard⟩
    · obtain ⟨u⟩ := hne
      exact ⟨f u.1, hfu u⟩
    · intro i hi j hj
      obtain ⟨u, rfl⟩ := hlift i hi
      obtain ⟨v, rfl⟩ := hlift j hj
      exact key1 u v ((SimpleGraph.reachable_iff_reflTransGen u v).mp (hpre u v))
  · rintro ⟨hne, hconn, hcard⟩
    refine ⟨⟨fun u v => ?_, ?_⟩, hcard⟩
    · rw [SimpleGraph.reachable_iff_reflTransGen]
      exact key2 u (f v.1) (hconn _ (hfu u) _ (hfu v)) v rfl
    · obtain ⟨i, hi⟩ := hne
      obtain ⟨u, _⟩ := hlift i hi
      exact ⟨u⟩

/-! ### Active trees are the target's refreshable trees -/

theorem tr_active_iff {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {c d : ℕ} (hc : tr_Lab s c) (hd : tr_Lab s d) (hcd : c ≠ d)
    {S : Finset (Sym2 (RV s))} {D : Finset (RV s)}
    (h1 : ∀ z ∈ S, z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x))
    (h2 : ∀ v : RV s, x v.1 = s.blank v.1 → v ∈ D) (dd : Finset (RV s)) :
    Endpoint.Pinning.Cube.Active (Potts.hard S) (flagList (arcA s) (arcP s) D) Finset.univ
        (toArc s x) (relabel s c) (relabel s d) dd ↔
      dd.image Subtype.val ∈ tr_GT s x c d ((D ∩ tr_Yv s x c d).image Subtype.val)
        ((S ∩ tr_Ev s x c d).image (tr_ord s)) := by
  set Y := s.eligible x c d with hY
  set en := (D ∩ tr_Yv s x c d).image Subtype.val with hen
  set im := (S ∩ tr_Ev s x c d).image (tr_ord s) with him_def
  have hYR : Y ⊆ s.remainder := tr_eligible_sub s x c d
  have him_Ed : ∀ e ∈ im, e ∈ tr_Ed s x c d := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
  have him : ∀ e ∈ im, e.1 < e.2 := fun e he =>
    (st_mem_active.mp (tr_mem_Ed.mp (him_Ed e he)).1).1
  have himY : ∀ i j, adjacent im i j → i ∈ Y ∧ j ∈ Y := by
    intro i j h
    rcases h with h | h
    · have h' := tr_mem_Ed.mp (him_Ed _ h)
      exact ⟨h'.2.1, h'.2.2.1⟩
    · have h' := tr_mem_Ed.mp (him_Ed _ h)
      exact ⟨h'.2.2.1, h'.2.1⟩
  have hadjY : ∀ i j, adjacent (onSet im Y) i j ↔ adjacent im i j := by
    intro i j
    rw [tr_adj_onSet]
    exact ⟨fun h => h.1, fun h => ⟨h, himY i j h⟩⟩
  have hen_mem : ∀ v : RV s, v.1 ∈ Y → (v.1 ∈ en ↔ v ∈ D) := by
    intro v hv
    rw [hen, Subtype.val_injective.mem_finset_image, Finset.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
  unfold Endpoint.Pinning.Cube.Active tr_GT
  rw [Finset.mem_filter, tr_mem_components]
  constructor
  · rintro ⟨-, htree, hlab, hclos⟩
    have hCY : dd.image Subtype.val ⊆ Y := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact (tr_K1 hx hc hd v).mp (hlab v hv).1
    have hadj : ∀ u ∈ dd, ∀ v ∈ dd, (Potts.hard S).Adj u v ↔ adjacent im u.1 v.1 :=
      fun u hu v hv => tr_K3 hx h1 (hCY (Finset.mem_image_of_mem _ hu))
        (hCY (Finset.mem_image_of_mem _ hv))
    obtain ⟨hne, hconn, hcard⟩ :=
      (tr_isTree_iff (Potts.hard S) Subtype.val Subtype.val_injective dd im him hadj).mp htree
    refine ⟨⟨hCY, hne, hconn, ?_⟩, hcard, ?_⟩
    · intro i hi j hij
      rw [hadjY] at hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      have hjY := (himY _ _ hij).2
      have hv := hclos u hu ⟨j, hYR hjY⟩ ((tr_K3 hx h1 (hCY hi) hjY).mpr hij)
        ((tr_K1 hx hc hd _).mpr hjY)
      exact Finset.mem_image_of_mem Subtype.val hv
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      have hvY := hCY hi
      rcases (tr_K2 hx hc hd hcd h2 v hvY).mp ⟨(hlab v hv).2.1, (hlab v hv).2.2⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, (hen_mem v hvY).mpr h.2⟩
  · rintro ⟨⟨hCY, hne, hconn, hclos⟩, hcard, hacc⟩
    have hadj : ∀ u ∈ dd, ∀ v ∈ dd, (Potts.hard S).Adj u v ↔ adjacent im u.1 v.1 :=
      fun u hu v hv => tr_K3 hx h1 (hCY (Finset.mem_image_of_mem _ hu))
        (hCY (Finset.mem_image_of_mem _ hv))
    refine ⟨Finset.subset_univ _, (tr_isTree_iff (Potts.hard S) Subtype.val Subtype.val_injective dd im
      him hadj).mpr ⟨hne, hconn, hcard⟩, ?_, ?_⟩
    · intro v hv
      have hvY := hCY (Finset.mem_image_of_mem _ hv)
      refine ⟨(tr_K1 hx hc hd v).mpr hvY, (tr_K2 hx hc hd hcd h2 v hvY).mpr ?_⟩
      rcases hacc v.1 (Finset.mem_image_of_mem _ hv) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, (hen_mem v hvY).mp h.2⟩
    · intro u hu v huv hvlab
      have hvY := (tr_K1 hx hc hd v).mp hvlab
      have huY := hCY (Finset.mem_image_of_mem _ hu)
      have h := hclos u.1 (Finset.mem_image_of_mem _ hu) v.1
        ((hadjY _ _).mpr ((tr_K3 hx h1 huY hvY).mp huv))
      exact Subtype.val_injective.mem_finset_image.mp h

theorem tr_trees_eq {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {c d : ℕ} (hc : tr_Lab s c) (hd : tr_Lab s d) (hcd : c ≠ d)
    {S : Finset (Sym2 (RV s))} {D : Finset (RV s)}
    (h1 : ∀ z ∈ S, z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x))
    (h2 : ∀ v : RV s, x v.1 = s.blank v.1 → v ∈ D) :
    trees (Potts.hard S) (flagList (arcA s) (arcP s) D) (toArc s x) (relabel s c) (relabel s d) =
      (tr_GT s x c d ((D ∩ tr_Yv s x c d).image Subtype.val)
        ((S ∩ tr_Ev s x c d).image (tr_ord s))).image (tr_dn s) := by
  ext dd
  rw [Endpoint.Pinning.Cube.mem_trees, tr_active_iff hx hc hd hcd h1 h2, Finset.mem_image]
  constructor
  · intro h
    exact ⟨_, h, tr_dn_image s dd⟩
  · rintro ⟨C, hC, rfl⟩
    rw [tr_image_dn s ((tr_GT_spec hC).2.1.trans (tr_eligible_sub s x c d))]
    exact hC

theorem tr_toArc_flipT {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {c d : ℕ} (hc : tr_Lab s c) (hd : tr_Lab s d) (U : Finset (Finset (Fin s.g.n))) :
    toArc s (tr_flipT x c d U) =
      Potts.flip (toArc s x) (relabel s c) (relabel s d) (U.image (tr_dn s)) := by
  funext v
  have hiff : (∃ C ∈ U, v.1 ∈ C) ↔ (∃ D ∈ U.image (tr_dn s), v ∈ D) := by
    constructor
    · rintro ⟨C, hC, hv⟩
      exact ⟨tr_dn s C, Finset.mem_image_of_mem _ hC,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · rintro ⟨D, hD, hv⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨C, hC, (Finset.mem_filter.mp hv).2⟩
  simp only [toArc, tr_flipT, Potts.flip]
  split_ifs with h1 h2 h2
  · exact tr_relabel_exchange hc hd (tr_chain_lab hx v)
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- One flag instance of the archive, for the pair of labels `(c, d)`. -/
theorem tr_hat_eq {s : Estimator.Setup} {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (hy : y ∈ chainStates s) {c d : ℕ} (hc : tr_Lab s c) (hd : tr_Lab s d) (hcd : c ≠ d)
    {S : Finset (Sym2 (RV s))} {D : Finset (RV s)}
    (h1 : ∀ z ∈ S, z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x))
    (h2 : ∀ v : RV s, x v.1 = s.blank v.1 → v ∈ D) :
    hat (Potts.hard S) (flagList (arcA s) (arcP s) D) (fun z => if z = toArc s y then (1 : ℝ) else 0)
        (toArc s x) (relabel s c) (relabel s d) ∅ =
      tr_Phi s x c d y ((D ∩ tr_Yv s x c d).image Subtype.val)
        ((S ∩ tr_Ev s x c d).image (tr_ord s)) := by
  have hab : relabel s c ≠ relabel s d := fun h => hcd (tr_relabel_inj hc hd h)
  rw [kf_hat_delta hab, tr_trees_eq hx hc hd hcd h1 h2]
  set G := tr_GT s x c d ((D ∩ tr_Yv s x c d).image Subtype.val)
    ((S ∩ tr_Ev s x c d).image (tr_ord s)) with hG
  have hGR : ∀ C ∈ G, C ⊆ s.remainder := fun C hC =>
    (tr_GT_spec hC).2.1.trans (tr_eligible_sub s x c d)
  have hinj : Set.InjOn (tr_dn s) ↑G := by
    intro C hC C' hC' h
    rw [← tr_image_dn s (hGR C hC), ← tr_image_dn s (hGR C' hC'), h]
  rw [Finset.card_image_of_injOn hinj]
  unfold tr_Phi
  rw [← hG]
  have hiff : (∃ T ⊆ G.image (tr_dn s),
      Potts.flip (toArc s x) (relabel s c) (relabel s d) T = toArc s y) ↔
      ∃ U ⊆ G, tr_flipT x c d U = y := by
    constructor
    · rintro ⟨T, hT, hTe⟩
      refine ⟨G.filter (fun C => tr_dn s C ∈ T), Finset.filter_subset _ _, ?_⟩
      have hTU : (G.filter (fun C => tr_dn s C ∈ T)).image (tr_dn s) = T := by
        ext D'
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨C, ⟨_, hC⟩, rfl⟩
          exact hC
        · intro hD'
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hT hD')
          exact ⟨C, ⟨hC, hD'⟩, rfl⟩
      apply toArc_injOn s (tr_flipT_mem hx (Finset.filter_subset _ _)) hy
      rw [tr_toArc_flipT hx hc hd, hTU, hTe]
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U.image (tr_dn s), Finset.image_subset_image hU, (tr_toArc_flipT hx hc hd U).symm⟩
  by_cases h : ∃ U ⊆ G, tr_flipT x c d U = y
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-! ### Marginalizing the archive's flags -/

theorem tr_bprod_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (π : ι → ℝ) (U : Finset ι) :
    bprod π U = tr_bw (fun i b => if b then π i else 1 - π i) Finset.univ U := by
  unfold bprod tr_bw
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ U <;> simp [h]

theorem tr_clampR {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : clampR q = q := by
  unfold clampR
  rw [min_eq_right h1, max_eq_right h0]

theorem tr_w_bern (q : ℝ) (b : Bool) : (FDist.bern q).w b = cond b (clampR q) (1 - clampR q) :=
  rfl

theorem tr_flags_of_ne {s : Estimator.Setup} {γ : Fin s.g.n → Fin s.g.n → ℚ}
    {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    {F : Finset (Sym2 (RV s)) × Finset (RV s)}
    (hF : flagLaw (edgeProb (arcG s) (arcBeta s γ) (toArc s x))
      (siteProb (arcLam s) (arcP s) (toArc s x)) F ≠ 0) :
    (∀ z ∈ F.1, z ∈ (arcG s).edgeFinset ∧ z ∉ Potts.mono (arcG s) (toArc s x)) ∧
      (∀ v : RV s, x v.1 = s.blank v.1 → v ∈ F.2) := by
  unfold flagLaw bprod at hF
  constructor
  · intro z hz
    by_contra hne
    apply hF
    have h0 : edgeProb (arcG s) (arcBeta s γ) (toArc s x) z = 0 := by
      unfold edgeProb
      rw [if_neg hne]
    rw [Finset.prod_eq_zero (Finset.mem_univ z) (by simp only [hz, h0, ↓reduceIte]), zero_mul]
  · intro v hv
    by_contra hnot
    have hb : v ∈ blanks (arcP s) (toArc s x) := (tr_mem_blanks hx v).mpr hv
    apply hF
    have h0 : siteProb (arcLam s) (arcP s) (toArc s x) v = 1 := by
      unfold siteProb
      rw [if_pos hb]
    rw [Finset.prod_eq_zero (s := Finset.univ) (i := v) (Finset.mem_univ v)
      (by simp only [hnot, h0, ↓reduceIte, sub_self]), mul_zero]

theorem tr_arc_pair {s : Estimator.Setup} (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (hγ : ∀ i j, s.g.graph.Adj i j → 0 ≤ γ i j ∧ γ i j ≤ 1) (hbw : s.blankWeight ≤ 1)
    {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (hy : y ∈ chainStates s) {c d : ℕ}
    (hc : tr_Lab s c) (hd : tr_Lab s d) (hcd : c ≠ d) :
    ∑ F : Finset (Sym2 (RV s)) × Finset (RV s),
        flagLaw (edgeProb (arcG s) (arcBeta s γ) (toArc s x))
          (siteProb (arcLam s) (arcP s) (toArc s x)) F *
        hat (Potts.hard F.1) (flagList (arcA s) (arcP s) F.2)
          (fun z => if z = toArc s y then (1 : ℝ) else 0) (toArc s x) (relabel s c)
          (relabel s d) ∅ =
      ∑ en ∈ (s.eligible x c d).powerset, tr_bw (tr_wEn s x) (s.eligible x c d) en *
        ∑ im ∈ (tr_Ed s x c d).powerset, tr_bw (tr_wIm s γ) (tr_Ed s x c d) im *
          tr_Phi s x c d y en im := by
  set πE := edgeProb (arcG s) (arcBeta s γ) (toArc s x) with hπE
  set πV := siteProb (arcLam s) (arcP s) (toArc s x) with hπV
  have hbw0 : (0 : ℝ) ≤ ((s.blankWeight : ℚ) : ℝ) := by exact_mod_cast bs_blankWeight_nonneg s
  have hbw1 : ((s.blankWeight : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hbw
  have hwV : ∀ v ∈ tr_Yv s x c d, tr_wEn s x v.1 = fun b => if b then πV v else 1 - πV v := by
    intro v _
    funext b
    simp only [tr_wEn, hπV, siteProb, tr_mem_blanks hx, arcLam]
    by_cases hb : x v.1 = s.blank v.1
    · rw [if_pos hb, if_pos hb]
      cases b <;> simp [tr_w_dirac]
    · rw [if_neg hb, if_neg hb, tr_w_bern, tr_clampR hbw0 hbw1]
      cases b <;> rfl
  have hwE : ∀ z ∈ tr_Ev s x c d,
      tr_wIm s γ (tr_ord s z) = fun b => if b then πE z else 1 - πE z := by
    intro z hz
    funext b
    have hspec := tr_Ev_spec hx hz
    have hact := (tr_mem_Ed.mp (Finset.mem_filter.mp hz).2).1
    obtain ⟨hg0, hg1⟩ := hγ _ _ (adj_of_mem_activeEdges hact)
    have hq0 : (0 : ℝ) ≤ ((1 - γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) := by
      push_cast
      have : ((γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hg1
      linarith
    have hq1 : ((1 - γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) ≤ 1 := by
      push_cast
      have : (0 : ℝ) ≤ ((γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) := by exact_mod_cast hg0
      linarith
    have hπ : πE z = ((1 - γ (tr_ord s z).1 (tr_ord s z).2 : ℚ) : ℝ) := by
      rw [hπE]
      unfold edgeProb
      rw [if_pos ⟨hspec.1, hspec.2⟩, tr_arcBeta_eq]
      push_cast
      ring
    simp only [tr_wIm, tr_w_bern, tr_clampR hq0 hq1, hπ]
    cases b <;> rfl
  have step1 : ∀ F : Finset (Sym2 (RV s)) × Finset (RV s),
      flagLaw πE πV F * hat (Potts.hard F.1) (flagList (arcA s) (arcP s) F.2)
          (fun z => if z = toArc s y then (1 : ℝ) else 0) (toArc s x) (relabel s c)
          (relabel s d) ∅ =
        bprod πE F.1 * (bprod πV F.2 * tr_Phi s x c d y
          ((F.2 ∩ tr_Yv s x c d).image Subtype.val) ((F.1 ∩ tr_Ev s x c d).image (tr_ord s))) := by
    intro F
    by_cases hF : flagLaw πE πV F = 0
    · rw [hF, zero_mul]
      unfold flagLaw at hF
      rw [← mul_assoc, hF, zero_mul]
    · obtain ⟨h1, h2⟩ := tr_flags_of_ne hx hF
      rw [tr_hat_eq hx hy hc hd hcd h1 h2]
      unfold flagLaw
      ring
  have step2 : ∀ im : EdgeSet s.g.n, ∑ D : Finset (RV s),
      bprod πV D * tr_Phi s x c d y ((D ∩ tr_Yv s x c d).image Subtype.val) im =
        ∑ en ∈ (s.eligible x c d).powerset, tr_bw (tr_wEn s x) (s.eligible x c d) en *
          tr_Phi s x c d y en im := by
    intro im
    have hm := tr_marg (fun v b => if b then πV v else 1 - πV v) (tr_Yv s x c d) Finset.univ
      (fun i _ _ => by simp) (fun W => tr_Phi s x c d y (W.image Subtype.val) im)
    have hr := tr_reindex Subtype.val Subtype.val_injective (tr_Yv s x c d)
      (fun v b => if b then πV v else 1 - πV v) (tr_wEn s x) hwV
      (fun en => tr_Phi s x c d y en im)
    rw [Finset.univ_inter] at hm
    rw [tr_Yv_image] at hr
    rw [← hr, ← hm, Finset.powerset_univ]
    refine Fintype.sum_congr _ _ fun D => ?_
    rw [tr_bprod_eq]
  have step3 : ∀ en : Finset (Fin s.g.n), ∑ S : Finset (Sym2 (RV s)),
      bprod πE S * tr_Phi s x c d y en ((S ∩ tr_Ev s x c d).image (tr_ord s)) =
        ∑ im ∈ (tr_Ed s x c d).powerset, tr_bw (tr_wIm s γ) (tr_Ed s x c d) im *
          tr_Phi s x c d y en im := by
    intro en
    have hm := tr_marg (fun z b => if b then πE z else 1 - πE z) (tr_Ev s x c d) Finset.univ
      (fun i _ _ => by simp) (fun W => tr_Phi s x c d y en (W.image (tr_ord s)))
    have hr := tr_reindex (tr_ord s) (tr_ord_inj s) (tr_Ev s x c d)
      (fun z b => if b then πE z else 1 - πE z) (tr_wIm s γ) hwE
      (fun im => tr_Phi s x c d y en im)
    rw [Finset.univ_inter] at hm
    rw [tr_Ev_image] at hr
    rw [← hr, ← hm, Finset.powerset_univ]
    refine Fintype.sum_congr _ _ fun S => ?_
    rw [tr_bprod_eq]
  calc _ = ∑ S : Finset (Sym2 (RV s)), ∑ D : Finset (RV s), bprod πE S * (bprod πV D *
          tr_Phi s x c d y ((D ∩ tr_Yv s x c d).image Subtype.val)
            ((S ∩ tr_Ev s x c d).image (tr_ord s))) := by
        rw [Fintype.sum_congr _ _ step1, Fintype.sum_prod_type]
    _ = ∑ S : Finset (Sym2 (RV s)), bprod πE S *
          ∑ en ∈ (s.eligible x c d).powerset, tr_bw (tr_wEn s x) (s.eligible x c d) en *
            tr_Phi s x c d y en ((S ∩ tr_Ev s x c d).image (tr_ord s)) := by
        refine Fintype.sum_congr _ _ fun S => ?_
        rw [← Finset.mul_sum, step2]
    _ = ∑ en ∈ (s.eligible x c d).powerset, tr_bw (tr_wEn s x) (s.eligible x c d) en *
          ∑ S : Finset (Sym2 (RV s)), bprod πE S *
            tr_Phi s x c d y en ((S ∩ tr_Ev s x c d).image (tr_ord s)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun en _ => Finset.sum_congr rfl fun S _ => ?_
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun en _ => ?_
        rw [step3]

/-- **Per pair.** For two distinct labels, the target's refresh is the archive's flag average of
the full refresh of the pair, read through the dictionary. -/
theorem refreshD_eq_pair (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (hγ : ∀ i j, s.g.graph.Adj i j → 0 ≤ γ i j ∧ γ i j ≤ 1) (hbw : s.blankWeight ≤ 1)
    {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (hy : y ∈ chainStates s) {c d : ℕ}
    (hc : c ∈ s.labels) (hd : d ∈ s.labels) (hcd : c ≠ d) :
    (refreshD s γ x c d).w y =
      ∑ F : Finset (Sym2 (RV s)) × Finset (RV s),
        flagLaw (edgeProb (arcG s) (arcBeta s γ) (toArc s x))
          (siteProb (arcLam s) (arcP s) (toArc s x)) F *
        hat (Potts.hard F.1) (flagList (arcA s) (arcP s) F.2)
          (fun z => if z = toArc s y then (1 : ℝ) else 0) (toArc s x) (relabel s c)
          (relabel s d) ∅ := by
  rw [tr_refreshD_eq s γ x hcd y,
    tr_arc_pair γ hγ hbw hx hy (tr_mem_labels.mp hc) (tr_mem_labels.mp hd) hcd]

/-! ## Label indices -/

theorem tr_labels_nodup (s : Estimator.Setup) : s.labels.Nodup := by
  unfold Estimator.Setup.labels
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, (Finset.sort_nodup _ _).map (blank_injective s), ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_sort] at ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact tr_blank_notMem_names s i (hab ▸ ha)

theorem tr_labels_length (s : Estimator.Setup) :
    s.labels.length = arcP s + Fintype.card (RV s) := by
  unfold Estimator.Setup.labels
  rw [List.length_append, List.length_map, Finset.length_sort, Finset.length_sort,
    Fintype.card_coe]
  rfl

theorem tr_relabel_get_lt (s : Estimator.Setup) {a : ℕ} (h : a < s.labels.length) :
    relabel s (s.labels[a]'h) < 2 ^ s.r :=
  lt_of_lt_of_le (tr_relabel_lt (tr_mem_labels.mp (List.getElem_mem h))) (arcP_add_card_le s)

/-- The archive's index of the target's label index `a`; the identity above the labels. -/
def tr_phi (s : Estimator.Setup) (a : Fin (2 ^ s.r)) : Fin (2 ^ s.r) :=
  if h : a.1 < s.labels.length then ⟨relabel s (s.labels[a.1]'h), tr_relabel_get_lt s h⟩
  else a

theorem tr_phi_inj (s : Estimator.Setup) : Function.Injective (tr_phi s) := by
  intro a b h
  have hlen := tr_labels_length s
  unfold tr_phi at h
  by_cases ha : a.1 < s.labels.length <;> by_cases hb : b.1 < s.labels.length
  · rw [dif_pos ha, dif_pos hb] at h
    have h' : relabel s (s.labels[a.1]'ha) = relabel s (s.labels[b.1]'hb) :=
      congrArg Fin.val h
    have e := tr_relabel_inj (tr_mem_labels.mp (List.getElem_mem ha))
      (tr_mem_labels.mp (List.getElem_mem hb)) h'
    exact Fin.ext ((tr_labels_nodup s).getElem_inj_iff.mp e)
  · rw [dif_pos ha, dif_neg hb] at h
    have h1 := tr_relabel_lt (tr_mem_labels.mp (List.getElem_mem ha))
    have h' : relabel s (s.labels[a.1]'ha) = b.1 := congrArg Fin.val h
    omega
  · rw [dif_neg ha, dif_pos hb] at h
    have h1 := tr_relabel_lt (tr_mem_labels.mp (List.getElem_mem hb))
    have h' : a.1 = relabel s (s.labels[b.1]'hb) := congrArg Fin.val h
    omega
  · rw [dif_neg ha, dif_neg hb] at h
    exact h

/-! ## The two kernels, pair by pair -/

/-- The archive's term for the ordered pair `(a, b)`, averaged over the flags. -/
def tr_Arc (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x y : Fin s.g.n → ℕ)
    (a b : ℕ) : ℝ :=
  ∑ F : Finset (Sym2 (RV s)) × Finset (RV s),
    flagLaw (edgeProb (arcG s) (arcBeta s γ) (toArc s x))
      (siteProb (arcLam s) (arcP s) (toArc s x)) F *
    hat (Potts.hard F.1) (flagList (arcA s) (arcP s) F.2)
      (fun z => if z = toArc s y then (1 : ℝ) else 0) (toArc s x) a b ∅

/-- The target's term for the label indices `(a, b)`. -/
def tr_T (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x y : Fin s.g.n → ℕ)
    (a b : ℕ) : ℝ :=
  if h : a < s.labels.length ∧ b < s.labels.length then
    (refreshD s γ x (s.labels[a]'h.1) (s.labels[b]'h.2)).w y
  else (FDist.dirac x).w y

theorem tr_Arc_of_hat {s : Estimator.Setup} {γ : Fin s.g.n → Fin s.g.n → ℚ}
    {x y : Fin s.g.n → ℕ} {a b : ℕ}
    (h : ∀ F : Finset (Sym2 (RV s)) × Finset (RV s),
      hat (Potts.hard F.1) (flagList (arcA s) (arcP s) F.2)
        (fun z => if z = toArc s y then (1 : ℝ) else 0) (toArc s x) a b ∅ =
          if toArc s x = toArc s y then 1 else 0) :
    tr_Arc s γ x y a b = if toArc s x = toArc s y then 1 else 0 := by
  unfold tr_Arc
  simp only [h]
  rw [← Finset.sum_mul, sum_flagLaw, one_mul]

theorem tr_hat_empty {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) {a b : ℕ}
    (h : trees H L x a b = ∅) : hat H L f x a b ∅ = f x := by
  unfold hat
  rw [h]
  simp [flip_empty, CubeCalc.chi_empty_left]

theorem tr_notMem_palette {s : Estimator.Setup} (D : Finset (RV s)) {a : ℕ}
    (ha : arcP s + Fintype.card (RV s) ≤ a) :
    a ∉ palette (flagList (arcA s) (arcP s) D) := by
  intro h
  unfold palette at h
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
  have hv' : a ∈ fullList (arcA s) (arcP s) v := by
    unfold flagList at hv
    split_ifs at hv
    · exact hv
    · exact Finset.mem_insert_of_mem hv
  unfold fullList at hv'
  rcases Finset.mem_insert.mp hv' with h1 | h1
  · rw [h1] at ha
    unfold Potts.blank at ha
    have := (Fintype.equivFin (RV s) v).isLt
    omega
  · have := Finset.mem_range.mp (arcA_subset s v h1)
    omega

theorem tr_dirac_w {s : Estimator.Setup} {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (hy : y ∈ chainStates s) :
    (FDist.dirac x).w y = if toArc s x = toArc s y then 1 else 0 := by
  rw [tr_w_dirac]
  by_cases h : x = y
  · subst h
    simp
  · have h' : toArc s x ≠ toArc s y := fun e => h (toArc_injOn s hx hy e)
    rw [if_neg (Ne.symm h), if_neg h']

theorem tr_T_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (hγ : ∀ i j, s.g.graph.Adj i j → 0 ≤ γ i j ∧ γ i j ≤ 1) (hbw : s.blankWeight ≤ 1)
    {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (hy : y ∈ chainStates s)
    (a b : Fin (2 ^ s.r)) :
    tr_T s γ x y a b = tr_Arc s γ x y (tr_phi s a) (tr_phi s b) := by
  have hlen := tr_labels_length s
  unfold tr_T
  split_ifs with h
  · have hpa : ((tr_phi s a : Fin (2 ^ s.r)) : ℕ) = relabel s (s.labels[a.1]'h.1) := by
      unfold tr_phi
      rw [dif_pos h.1]
    have hpb : ((tr_phi s b : Fin (2 ^ s.r)) : ℕ) = relabel s (s.labels[b.1]'h.2) := by
      unfold tr_phi
      rw [dif_pos h.2]
    rw [hpa, hpb]
    by_cases hab : a.1 = b.1
    · have e : s.labels[a.1]'h.1 = s.labels[b.1]'h.2 := by simp only [hab]
      rw [e, id_refreshD_eq, if_pos rfl, tr_dirac_w hx hy]
      symm
      refine tr_Arc_of_hat fun F => ?_
      rw [← kf_refresh_full, refresh_self]
    · have hcd : s.labels[a.1]'h.1 ≠ s.labels[b.1]'h.2 :=
        fun e => hab ((tr_labels_nodup s).getElem_inj_iff.mp e)
      exact refreshD_eq_pair s γ hγ hbw hx hy (List.getElem_mem _) (List.getElem_mem _) hcd
  · rw [tr_dirac_w hx hy]
    symm
    refine tr_Arc_of_hat fun F => ?_
    rw [tr_hat_empty]
    rw [not_and_or] at h
    apply trees_eq_empty_of_not_mem
    rcases h with h | h
    · left
      have e : ((tr_phi s a : Fin (2 ^ s.r)) : ℕ) = a.1 := by
        unfold tr_phi
        rw [dif_neg h]
      rw [e]
      exact tr_notMem_palette F.2 (by omega)
    · right
      have e : ((tr_phi s b : Fin (2 ^ s.r)) : ℕ) = b.1 := by
        unfold tr_phi
        rw [dif_neg h]
      rw [e]
      exact tr_notMem_palette F.2 (by omega)

theorem tr_w_coin (b : Bool) : FDist.coin.w b = 1 / 2 := rfl

theorem tr_E_unif (k : ℕ) (φ : ℕ → ℝ) :
    tr_E (FDist.unif k) φ = ∑ a : Fin (2 ^ k), 1 / 2 ^ k * φ a := by
  unfold tr_E
  change ∑ a ∈ Finset.range (2 ^ k), (if a < 2 ^ k then (1 : ℝ) / 2 ^ k else 0) * φ a = _
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos a.2]

/-- The target's step, pair by pair. -/
theorem tr_stepD_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x y : Fin s.g.n → ℕ) :
    (stepD s γ x).w y = 1 / 2 * ((∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r),
      tr_T s γ x y a b) / 4 ^ s.r) + 1 / 2 * (FDist.dirac x).w y := by
  unfold stepD
  rw [tr_w_bind, tr_E_bool]
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, tr_w_coin]
  rw [tr_w_bind, tr_E_unif]
  congr 2
  have h4 : (4 : ℝ) ^ s.r = 2 ^ s.r * 2 ^ s.r := by
    rw [← mul_pow]
    norm_num
  rw [h4, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tr_w_bind, tr_E_unif, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hM : (match s.labels[(a : ℕ)]?, s.labels[(b : ℕ)]? with
      | some c, some d => refreshD s γ x c d
      | _, _ => FDist.dirac x).w y = tr_T s γ x y a b := by
    unfold tr_T
    by_cases ha : (a : ℕ) < s.labels.length <;> by_cases hb : (b : ℕ) < s.labels.length
    · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, dif_pos ⟨ha, hb⟩]
    · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_none (not_lt.mp hb),
        dif_neg (fun h => hb h.2)]
    · rw [List.getElem?_eq_none (not_lt.mp ha), dif_neg (fun h => ha h.1)]
    · rw [List.getElem?_eq_none (not_lt.mp ha), dif_neg (fun h => ha h.1)]
  have key : ∀ t : ℝ, t = tr_T s γ x y a b →
      1 / 2 ^ s.r * (1 / 2 ^ s.r * t) = tr_T s γ x y a b / (2 ^ s.r * 2 ^ s.r) := by
    intro t ht
    rw [ht]
    field_simp
  exact key _ hM

/-- The archive's kernel, pair by pair. -/
theorem tr_kfull_eq (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x y : Fin s.g.n → ℕ) :
    kfull (arcG s) (arcBeta s γ) (arcLam s) (arcA s) (arcP s) s.r (toArc s x) (toArc s y) =
      1 / 2 * (if toArc s x = toArc s y then 1 else 0) +
        1 / 2 * ((∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r), tr_Arc s γ x y a b) / 4 ^ s.r) := by
  unfold kfull kernelWith
  simp only [kf_moveKernel_full, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, sum_flagLaw, one_mul]
  · unfold tr_Arc
    have hswap : ∀ g : Fin (2 ^ s.r) → Fin (2 ^ s.r) →
        Finset (Sym2 (RV s)) × Finset (RV s) → ℝ,
        ∑ a, ∑ b, ∑ F, g a b F = ∑ F, ∑ a, ∑ b, g a b F := by
      intro g
      calc ∑ a, ∑ b, ∑ F, g a b F = ∑ a, ∑ F, ∑ b, g a b F :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ F, ∑ a, ∑ b, g a b F := Finset.sum_comm
    rw [hswap, Finset.sum_div, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun F => ?_
    simp only [← Finset.mul_sum]
    ring

/-- **Label reindexing.** The sum over ordered pairs of label indices of the target's terms is
the sum over ordered pairs of archive labels of the archive's terms: `tr_phi` is a permutation
of `Fin (2^r)`. -/
theorem tr_pair_reindex (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (hγ : ∀ i j, s.g.graph.Adj i j → 0 ≤ γ i j ∧ γ i j ≤ 1) (hbw : s.blankWeight ≤ 1)
    {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (hy : y ∈ chainStates s) :
    ∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r), tr_T s γ x y a b =
      ∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r), tr_Arc s γ x y a b := by
  have hbij := Finite.injective_iff_bijective.mp (tr_phi_inj s)
  simp only [tr_T_eq s γ hγ hbw hx hy]
  calc ∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r), tr_Arc s γ x y (tr_phi s a) (tr_phi s b) =
        ∑ a : Fin (2 ^ s.r), ∑ b : Fin (2 ^ s.r), tr_Arc s γ x y (tr_phi s a) b :=
        Finset.sum_congr rfl fun a _ =>
          hbij.sum_comp (fun b : Fin (2 ^ s.r) => tr_Arc s γ x y (tr_phi s a) b)
    _ = _ := hbij.sum_comp (fun a : Fin (2 ^ s.r) => ∑ b : Fin (2 ^ s.r), tr_Arc s γ x y a b)

/-! ## The main identity -/

/-- **The target's ideal step is the archive's full-refresh flag kernel**, read through the
dictionary `toArc`. The side conditions are those under which the target's exact Bernoulli
flags (`FDist.bern`, which clamps its parameter to `[0,1]`) have the archive's unclamped
probabilities `1 - γ` and `blankWeight`. -/
theorem stepD_eq_kfull (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (hγ : ∀ i j, s.g.graph.Adj i j → 0 ≤ γ i j ∧ γ i j ≤ 1) (hbw : s.blankWeight ≤ 1)
    {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) (hy : y ∈ chainStates s) :
    (stepD s γ x).w y =
      kfull (arcG s) (arcBeta s γ) (arcLam s) (arcA s) (arcP s) s.r (toArc s x) (toArc s y) := by
  rw [tr_stepD_eq, tr_kfull_eq, tr_dirac_w hx hy, tr_pair_reindex s γ hγ hbw hx hy]
  ring

/-- The support of one step stays among the sampler states. -/
theorem stepD_supp (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    {x : Fin s.g.n → ℕ} (hx : x ∈ chainStates s) :
    ∀ y ∈ (stepD s γ x).supp, y ∈ chainStates s := by
  intro y hy
  unfold stepD at hy
  obtain ⟨move, _, hy⟩ := tr_mem_bind_supp _ _ hy
  cases move
  · simp only [Bool.not_false, ↓reduceIte] at hy
    rw [tr_mem_dirac_supp hy]
    exact hx
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hy
    obtain ⟨a, _, hy⟩ := tr_mem_bind_supp _ _ hy
    obtain ⟨b, _, hy⟩ := tr_mem_bind_supp _ _ hy
    split at hy
    · exact tr_refreshD_supp s γ hx _ _ y hy
    · rw [tr_mem_dirac_supp hy]
      exact hx

theorem tr_blankWeight_le_one (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    s.blankWeight ≤ 1 := by
  unfold Estimator.Setup.blankWeight Estimator.Setup.θ
  have hn : (0 : ℚ) ≤ s.g.n := Nat.cast_nonneg _
  have hE : (0 : ℚ) ≤ s.g.activeEdges.card := Nat.cast_nonneg _
  have hθ0 : 0 ≤ s.η / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ)) := by
    positivity
  have hθ1 : s.η / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [div_le_one (by positivity)]
  have h1 : s.η * (s.η / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ))) ≤ 1 :=
    calc _ ≤ 1 * 1 := mul_le_mul hη1.le hθ1 hθ0 zero_le_one
      _ = 1 := by norm_num
  nlinarith

/-- **The chain of a stage.** -/
theorem stepD_schedule_eq_kfull (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (v : Fin s.g.n) (j : ℕ) {x y : Fin s.g.n → ℕ} (hx : x ∈ chainStates s)
    (hy : y ∈ chainStates s) :
    (stepD s (s.schedule v j) x).w y =
      kfull (arcG s) (arcBeta s (s.schedule v j)) (arcLam s) (arcA s) (arcP s) s.r
        (toArc s x) (toArc s y) :=
  stepD_eq_kfull s (s.schedule v j) (fun _ _ h => st_sched_nonneg s hvalid v j h)
    (tr_blankWeight_le_one s hη0 hη1) hx hy

end Forest.Est
