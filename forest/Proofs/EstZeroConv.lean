import Proofs.EstSign

/-!
# Est: the converse direction of the zero test

`Z_zero_imp_zeroCase`: if the partition function `Z` vanishes then some failed
hard component `C` has `sumFactors C = 0`.  Combined with the easy direction
`zeroCase_imp_Z_zero` of `Proofs.EstZero` this gives `zero_iff`, target (1).

The argument is a degeneracy (list colouring) argument.  Write `zeroEdges` for
the active edges of weight `0`.  They are hard edges, because `0 < θ`.  If no
failed component has vanishing `sumFactors`, every hard component carries a
colouring avoiding monochromatic zero edges: either the component is proper, so
it already avoids all monochromatic hard edges, or it is failed, and then the
promise `valid` forces the zero graph to be degenerate on that component.
Gluing these per-component colourings gives a configuration of positive weight,
so `0 < Z`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## Zero edges -/

/-- The active edges carrying weight exactly `0`. -/
def zeroEdges (s : Estimator.Setup) : EdgeSet s.g.n :=
  s.g.activeEdges.filter (fun e => s.g.β e.1 e.2 = 0)

theorem zeroEdges_def (s : Estimator.Setup) :
    zeroEdges s = s.g.activeEdges.filter (fun e => s.g.β e.1 e.2 = 0) := rfl

theorem mem_zeroEdges {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n} :
    e ∈ zeroEdges s ↔ e ∈ s.g.activeEdges ∧ s.g.β e.1 e.2 = 0 := by
  rw [zeroEdges_def]
  exact Finset.mem_filter

/-- Every listed active edge is a genuine adjacency. -/
theorem adj_of_mem_activeEdges {g : CountInput} {e : Fin g.n × Fin g.n}
    (he : e ∈ g.activeEdges) : g.graph.Adj e.1 e.2 :=
  (Finset.mem_filter.mp he).2.2

/-- Active edges are oriented, so they are not loops. -/
theorem ne_of_mem_activeEdges {g : CountInput} {e : Fin g.n × Fin g.n}
    (he : e ∈ g.activeEdges) : e.1 ≠ e.2 :=
  ((Finset.mem_filter.mp he).2.1).ne

/-- `θ < 1`: the hard threshold is below one as soon as `η < 1`. -/
theorem theta_lt_one (s : Estimator.Setup) (hη1 : s.η < 1) : s.θ < 1 := by
  unfold Estimator.Setup.θ
  rw [div_lt_one (by positivity)]
  have h1 : (0 : ℚ) ≤ (s.g.n : ℚ) := by positivity
  have h2 : (0 : ℚ) ≤ (s.g.activeEdges.card : ℚ) := by positivity
  nlinarith

/-- A zero edge is a hard edge, since `0 < θ`. -/
theorem zero_subset_hard (s : Estimator.Setup) (hη0 : 0 < s.η)
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ zeroEdges s) : e ∈ s.hardEdges := by
  refine Finset.mem_filter.mpr ⟨(mem_zeroEdges.mp he).1, ?_⟩
  rw [(mem_zeroEdges.mp he).2]
  exact theta_pos s hη0

/-- A hard adjacency is a graph adjacency. -/
theorem adj_of_hard_adj (s : Estimator.Setup) {v j : Fin s.g.n}
    (h : adjacent s.hardEdges v j) : s.g.graph.Adj v j := by
  rcases h with h | h
  · exact adj_of_mem_activeEdges (hard_subset_active h)
  · exact (adj_of_mem_activeEdges (hard_subset_active h)).symm

/-- A hard neighbour has activity below `θ`. -/
theorem beta_lt_theta_of_hard_adj (s : Estimator.Setup) (hf : s.g.factors)
    {v j : Fin s.g.n} (h : adjacent s.hardEdges v j) : s.g.β v j < s.θ := by
  rcases h with h | h
  · exact (Finset.mem_filter.mp h).2
  · have hadj : s.g.graph.Adj v j :=
      (adj_of_mem_activeEdges (hard_subset_active h)).symm
    rw [(hf v j hadj).1]
    exact (Finset.mem_filter.mp h).2

/-- A zero neighbour has activity `0`. -/
theorem beta_eq_zero_of_adjacent_zero (s : Estimator.Setup) (hf : s.g.factors)
    {v j : Fin s.g.n} (h : adjacent (zeroEdges s) v j) : s.g.β v j = 0 := by
  rcases h with h | h
  · exact (mem_zeroEdges.mp h).2
  · have hadj : s.g.graph.Adj v j :=
      (adj_of_mem_activeEdges (mem_zeroEdges.mp h).1).symm
    rw [(hf v j hadj).1]
    exact (mem_zeroEdges.mp h).2

/-! ## Zero degrees -/

/-- The zero neighbours of `v` in the whole graph. -/
def zeroNbr (s : Estimator.Setup) (v : Fin s.g.n) : Finset (Fin s.g.n) :=
  Finset.univ.filter (adjacent (zeroEdges s) v)

/-- The zero degree of `v`. -/
def zeroDeg (s : Estimator.Setup) (v : Fin s.g.n) : ℕ := (zeroNbr s v).card

theorem mem_zeroNbr {s : Estimator.Setup} {v j : Fin s.g.n} :
    j ∈ zeroNbr s v ↔ adjacent (zeroEdges s) v j := by
  simp only [zeroNbr, Finset.mem_filter, Finset.mem_univ, true_and]

theorem zeroDeg_eq (s : Estimator.Setup) (v : Fin s.g.n) :
    zeroDeg s v = (zeroNbr s v).card := rfl

theorem zeroNbr_subset_nbr (s : Estimator.Setup) (v : Fin s.g.n) :
    zeroNbr s v ⊆ nbr s.g.graph v := by
  intro j hj
  have hadj : adjacent (zeroEdges s) v j := mem_zeroNbr.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases hadj with h | h
  · exact adj_of_mem_activeEdges (mem_zeroEdges.mp h).1
  · exact (adj_of_mem_activeEdges (mem_zeroEdges.mp h).1).symm

theorem zeroNbr_term (s : Estimator.Setup) (hf : s.g.factors) (v : Fin s.g.n) :
    ∀ k ∈ zeroNbr s v, (1 : ℚ) - s.g.β v k = 1 := by
  intro k hk
  rw [beta_eq_zero_of_adjacent_zero s hf (mem_zeroNbr.mp hk), sub_zero]

theorem zeroNbr_sum (s : Estimator.Setup) (hf : s.g.factors) (v : Fin s.g.n) :
    (∑ k ∈ zeroNbr s v, ((1 : ℚ) - s.g.β v k)) = ((zeroNbr s v).card : ℚ) := by
  rw [Finset.sum_congr rfl (zeroNbr_term s hf v), Finset.sum_const, nsmul_eq_mul,
    mul_one]

theorem rest_terms_nonneg (s : Estimator.Setup) (hf : s.g.factors)
    (v : Fin s.g.n) :
    ∀ k ∈ nbr s.g.graph v \ zeroNbr s v, (0 : ℚ) ≤ (1 : ℚ) - s.g.β v k := by
  intro k hk
  have hknbr : k ∈ nbr s.g.graph v := (Finset.mem_sdiff.mp hk).1
  have hadj : s.g.graph.Adj v k := (Finset.mem_filter.mp hknbr).2
  have := (hf v k hadj).2.2
  linarith

theorem effective_eq (s : Estimator.Setup) (v : Fin s.g.n) :
    s.g.effective v = ∑ j ∈ nbr s.g.graph v, ((1 : ℚ) - s.g.β v j) := rfl

/-- **Step 2 (bound).**  The zero degree is at most the effective degree. -/
theorem zeroDeg_le_effective (s : Estimator.Setup) (hf : s.g.factors)
    (v : Fin s.g.n) : (zeroDeg s v : ℚ) ≤ s.g.effective v := by
  have hsd := Finset.sum_sdiff (f := fun k => (1 : ℚ) - s.g.β v k)
    (zeroNbr_subset_nbr s v)
  have hA := zeroNbr_sum s hf v
  have hR : 0 ≤ ∑ k ∈ nbr s.g.graph v \ zeroNbr s v, ((1 : ℚ) - s.g.β v k) :=
    Finset.sum_nonneg (rest_terms_nonneg s hf v)
  rw [effective_eq, zeroDeg_eq]
  linarith

/-- **Step 2 (promise).**  The zero degree is at most the list size. -/
theorem zeroDeg_le_card (s : Estimator.Setup) (hv : s.g.valid) (v : Fin s.g.n) :
    zeroDeg s v ≤ (s.g.L v).card := by
  have h : (zeroDeg s v : ℚ) ≤ ((s.g.L v).card : ℚ) :=
    le_trans (zeroDeg_le_effective s hv.1 v) (hv.2 v)
  exact_mod_cast h

/-- **Step 2 (equality case).**  If the list size of `v` equals its zero degree
then every hard neighbour of `v` is already a zero neighbour. -/
theorem hard_adj_imp_zero_adj (s : Estimator.Setup) (hv : s.g.valid)
    (hη1 : s.η < 1) {v : Fin s.g.n} (hcard : (s.g.L v).card = zeroDeg s v)
    {j : Fin s.g.n} (hj : adjacent s.hardEdges v j) :
    adjacent (zeroEdges s) v j := by
  by_contra hcon
  -- `j` is a graph neighbour of `v` outside the zero neighbourhood.
  have hadj : s.g.graph.Adj v j := adj_of_hard_adj s hj
  have hjnbr : j ∈ nbr s.g.graph v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hjout : j ∈ nbr s.g.graph v \ zeroNbr s v :=
    Finset.mem_sdiff.mpr ⟨hjnbr, fun hmem => hcon (mem_zeroNbr.mp hmem)⟩
  -- Split the effective degree into the zero part and the rest.
  have hsd := Finset.sum_sdiff (f := fun k => (1 : ℚ) - s.g.β v k)
    (zeroNbr_subset_nbr s v)
  have hA := zeroNbr_sum s hv.1 v
  have hle := hv.2 v
  rw [effective_eq] at hle
  have hcardQ : ((s.g.L v).card : ℚ) = ((zeroNbr s v).card : ℚ) := by
    rw [hcard, zeroDeg_eq]
  have hR : 0 ≤ ∑ k ∈ nbr s.g.graph v \ zeroNbr s v, ((1 : ℚ) - s.g.β v k) :=
    Finset.sum_nonneg (rest_terms_nonneg s hv.1 v)
  have hrest : (∑ k ∈ nbr s.g.graph v \ zeroNbr s v, ((1 : ℚ) - s.g.β v k)) = 0 := by
    linarith
  -- Every remaining term vanishes, so `β v j = 1`.
  have hterm : (1 : ℚ) - s.g.β v j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (rest_terms_nonneg s hv.1 v)).mp hrest j hjout
  have hlt := beta_lt_theta_of_hard_adj s hv.1 hj
  have hθ := theta_lt_one s hη1
  linarith

/-! ## Step 1: degeneracy -/

/-- **Step 1.**  If every nonempty subset of `S` has a vertex of small zero
degree inside it, then `S` can be coloured from its lists so that no zero edge
inside `S` is monochromatic. -/
theorem degeneracy_aux (s : Estimator.Setup) :
    ∀ (m : ℕ) (S : Finset (Fin s.g.n)), S.card ≤ m →
      (∀ T ⊆ S, T.Nonempty → ∃ v ∈ T,
          (T.filter (adjacent (zeroEdges s) v)).card < (s.g.L v).card) →
      ∃ y : Fin s.g.n → ℕ, (∀ i ∈ S, y i ∈ s.g.L i) ∧
        ∀ e ∈ onSet (zeroEdges s) S, y e.1 ≠ y e.2 := by
  intro m
  induction m with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i hi
      exact absurd hi (by simp)
    · intro e he
      exact absurd (Finset.mem_filter.mp he).2.1 (by simp)
  | succ m ih =>
    intro S hcard hdeg
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i hi
        exact absurd hi (by simp)
      · intro e he
        exact absurd (Finset.mem_filter.mp he).2.1 (by simp)
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S Finset.Subset.rfl hne
      have hcard' : (S.erase v).card ≤ m := by
        have h1 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
        have h2 : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hdeg' : ∀ T ⊆ S.erase v, T.Nonempty → ∃ v ∈ T,
          (T.filter (adjacent (zeroEdges s) v)).card < (s.g.L v).card := by
        intro T hT hTne
        exact hdeg T (hT.trans (Finset.erase_subset _ _)) hTne
      obtain ⟨y', hy'mem, hy'col⟩ := ih (S.erase v) hcard' hdeg'
      -- A colour of `L v` missed by the already coloured zero neighbours.
      have hBcard :
          (((S.erase v).filter (adjacent (zeroEdges s) v)).image y').card
            < (s.g.L v).card := by
        calc (((S.erase v).filter (adjacent (zeroEdges s) v)).image y').card
            ≤ ((S.erase v).filter (adjacent (zeroEdges s) v)).card :=
              Finset.card_image_le
          _ ≤ (S.filter (adjacent (zeroEdges s) v)).card := by
              refine Finset.card_le_card ?_
              intro k hk
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).1,
                  (Finset.mem_filter.mp hk).2⟩
          _ < (s.g.L v).card := hvdeg
      obtain ⟨c, hcL, hcB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBcard
      obtain ⟨y, hy⟩ : ∃ y : Fin s.g.n → ℕ, ∀ i, y i = if i = v then c else y' i :=
        ⟨fun i => if i = v then c else y' i, fun _ => rfl⟩
      refine ⟨y, ?_, ?_⟩
      · intro i hiS
        by_cases hiv : i = v
        · rw [hy i, if_pos hiv, hiv]
          exact hcL
        · rw [hy i, if_neg hiv]
          exact hy'mem i (Finset.mem_erase.mpr ⟨hiv, hiS⟩)
      · intro e he
        rw [hy e.1, hy e.2]
        have hmf := Finset.mem_filter.mp he
        have heZ : e ∈ zeroEdges s := hmf.1
        have he1 : e.1 ∈ S := hmf.2.1
        have he2 : e.2 ∈ S := hmf.2.2
        have hne12 : e.1 ≠ e.2 :=
          ne_of_mem_activeEdges (mem_zeroEdges.mp heZ).1
        by_cases h1 : e.1 = v
        · by_cases h2 : e.2 = v
          · exact absurd (h1.trans h2.symm) hne12
          · rw [if_pos h1, if_neg h2]
            intro hcc
            refine hcB (Finset.mem_image.mpr ⟨e.2, ?_, hcc.symm⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, he2⟩, ?_⟩
            refine Or.inl ?_
            have hpair : ((v, e.2) : Fin s.g.n × Fin s.g.n) = e := by rw [← h1]
            exact hpair ▸ heZ
        · by_cases h2 : e.2 = v
          · rw [if_neg h1, if_pos h2]
            intro hcc
            refine hcB (Finset.mem_image.mpr ⟨e.1, ?_, hcc⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, he1⟩, ?_⟩
            refine Or.inr ?_
            have hpair : ((e.1, v) : Fin s.g.n × Fin s.g.n) = e := by rw [← h2]
            exact hpair ▸ heZ
          · rw [if_neg h1, if_neg h2]
            refine hy'col e ?_
            exact Finset.mem_filter.mpr
              ⟨heZ, Finset.mem_erase.mpr ⟨h1, he1⟩, Finset.mem_erase.mpr ⟨h2, he2⟩⟩

theorem degeneracy (s : Estimator.Setup) (S : Finset (Fin s.g.n))
    (hdeg : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T,
        (T.filter (adjacent (zeroEdges s) v)).card < (s.g.L v).card) :
    ∃ y : Fin s.g.n → ℕ, (∀ i ∈ S, y i ∈ s.g.L i) ∧
      ∀ e ∈ onSet (zeroEdges s) S, y e.1 ≠ y e.2 :=
  degeneracy_aux s S.card S le_rfl hdeg

/-! ## Hard components -/

theorem onSet_univ (s : Estimator.Setup) :
    onSet s.hardEdges Finset.univ = s.hardEdges := by
  unfold onSet
  exact Finset.filter_true_of_mem
    (fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-- The hard reachability class of `i`. -/
def cls (s : Estimator.Setup) (i : Fin s.g.n) : Finset (Fin s.g.n) :=
  Finset.univ.filter fun j => Relation.ReflTransGen (adjacent s.hardEdges) i j

theorem mem_cls {s : Estimator.Setup} {i j : Fin s.g.n} :
    j ∈ cls s i ↔ Relation.ReflTransGen (adjacent s.hardEdges) i j := by
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_cls_self (s : Estimator.Setup) (i : Fin s.g.n) : i ∈ cls s i :=
  mem_cls.mpr Relation.ReflTransGen.refl

theorem cls_mem_components (s : Estimator.Setup) (i : Fin s.g.n) :
    cls s i ∈ components Finset.univ s.hardEdges := by
  unfold components
  rw [onSet_univ]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem exists_cls_of_mem_components (s : Estimator.Setup)
    {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges) :
    ∃ i, C = cls s i := by
  unfold components at hC
  rw [onSet_univ] at hC
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hC
  exact ⟨i, hi.symm⟩

theorem hard_adj_symm (s : Estimator.Setup) {i j : Fin s.g.n}
    (h : adjacent s.hardEdges i j) : adjacent s.hardEdges j i := h.symm

theorem reach_symm (s : Estimator.Setup) {i j : Fin s.g.n}
    (h : Relation.ReflTransGen (adjacent s.hardEdges) i j) :
    Relation.ReflTransGen (adjacent s.hardEdges) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hard_adj_symm s hbc) ih

theorem cls_eq_of_reach (s : Estimator.Setup) {i j : Fin s.g.n}
    (h : Relation.ReflTransGen (adjacent s.hardEdges) i j) : cls s i = cls s j := by
  ext k
  simp only [mem_cls]
  constructor
  · intro hik
    exact (reach_symm s h).trans hik
  · intro hjk
    exact h.trans hjk

/-- A set closed under hard adjacency contains the whole reachability class of
each of its members. -/
theorem reach_closed (s : Estimator.Setup) (T : Finset (Fin s.g.n))
    (hclosed : ∀ v ∈ T, ∀ j, adjacent s.hardEdges v j → j ∈ T)
    {a b : Fin s.g.n} (ha : a ∈ T)
    (h : Relation.ReflTransGen (adjacent s.hardEdges) a b) : b ∈ T := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hclosed _ ih _ hbc

/-! ## Step 3: a good colouring of each hard component -/

theorem exists_good_on_component (s : Estimator.Setup) (hv : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (hz : ¬ s.zeroCase)
    {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges) :
    ∃ y : Fin s.g.n → ℕ, (∀ j ∈ C, y j ∈ s.g.L j) ∧
      ∀ e ∈ onSet (zeroEdges s) C, y e.1 ≠ y e.2 := by
  by_cases hp : (s.proper C).Nonempty
  · -- A proper colouring avoids monochromatic hard edges, hence zero edges.
    obtain ⟨x, hx⟩ := hp
    simp only [Estimator.Setup.proper, Finset.mem_filter] at hx
    refine ⟨x, ?_, ?_⟩
    · intro j hj
      have h := (Fintype.mem_piFinset.mp hx.1) j
      rw [if_pos hj] at h
      exact h
    · intro e he
      refine hx.2 e ?_
      have hmf := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨zero_subset_hard s hη0 hmf.1, hmf.2⟩
  · -- A failed component: `sumFactors C ≠ 0` gives a hard edge of positive weight.
    have hCfail : C ∈ s.failed := Finset.mem_filter.mpr ⟨hC, hp⟩
    have hsum : s.sumFactors C ≠ 0 := fun h => hz ⟨C, hCfail, h⟩
    obtain ⟨e₀, he₀, hβ₀⟩ : ∃ e ∈ onSet s.hardEdges C, s.g.β e.1 e.2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hsum (Finset.sum_eq_zero hcon)
    refine degeneracy s C ?_
    intro T hT hTne
    by_contra hcon
    push_neg at hcon
    -- Every vertex of `T` is tight and its zero neighbourhood lies inside `T`.
    have hsubT : ∀ v, T.filter (adjacent (zeroEdges s) v) ⊆ zeroNbr s v := by
      intro v k hk
      exact mem_zeroNbr.mpr (Finset.mem_filter.mp hk).2
    have htight : ∀ v ∈ T, (s.g.L v).card = zeroDeg s v := by
      intro v hvT
      have h1 : zeroDeg s v ≤ (s.g.L v).card := zeroDeg_le_card s hv v
      have h2 : (s.g.L v).card ≤ (T.filter (adjacent (zeroEdges s) v)).card :=
        hcon v hvT
      have h3 : (T.filter (adjacent (zeroEdges s) v)).card ≤ zeroDeg s v := by
        rw [zeroDeg_eq]
        exact Finset.card_le_card (hsubT v)
      omega
    have hTzero : ∀ v ∈ T, T.filter (adjacent (zeroEdges s) v) = zeroNbr s v := by
      intro v hvT
      refine Finset.eq_of_subset_of_card_le (hsubT v) ?_
      have h2 : (s.g.L v).card ≤ (T.filter (adjacent (zeroEdges s) v)).card :=
        hcon v hvT
      have h1 : zeroDeg s v ≤ (s.g.L v).card := zeroDeg_le_card s hv v
      rw [← zeroDeg_eq]
      omega
    -- Hence `T` is closed under hard adjacency.
    have hclosed : ∀ v ∈ T, ∀ j, adjacent s.hardEdges v j → j ∈ T := by
      intro v hvT j hj
      have hzadj : adjacent (zeroEdges s) v j :=
        hard_adj_imp_zero_adj s hv hη1 (htight v hvT) hj
      have hmem : j ∈ zeroNbr s v := mem_zeroNbr.mpr hzadj
      rw [← hTzero v hvT] at hmem
      exact (Finset.mem_filter.mp hmem).1
    -- `T` is therefore all of `C`.
    obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
    obtain ⟨v₀, hv₀⟩ := hTne
    have hreach : Relation.ReflTransGen (adjacent s.hardEdges) i v₀ :=
      mem_cls.mp (hT hv₀)
    have hiT : i ∈ T := reach_closed s T hclosed hv₀ (reach_symm s hreach)
    have hCT : cls s i ⊆ T := by
      intro j hj
      exact reach_closed s T hclosed hiT (mem_cls.mp hj)
    have hTC : T = cls s i := Finset.Subset.antisymm hT hCT
    -- But then `e₀` is a zero edge, contradicting `0 < β e₀`.
    have h1 : e₀.1 ∈ T := by
      rw [hTC]
      exact (Finset.mem_filter.mp he₀).2.1
    have hzadj : adjacent (zeroEdges s) e₀.1 e₀.2 :=
      hard_adj_imp_zero_adj s hv hη1 (htight _ h1)
        (Or.inl (Finset.mem_filter.mp he₀).1)
    exact hβ₀ (beta_eq_zero_of_adjacent_zero s hv.1 hzadj)

/-! ## Steps 4 and 5: gluing and positivity -/

theorem Z_pos_of_not_zeroCase (s : Estimator.Setup) (hv : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (hz : ¬ s.zeroCase) : 0 < s.g.Z := by
  -- One witness per candidate class, so that a class gets a single colouring.
  have key : ∀ D : Finset (Fin s.g.n), ∃ y : Fin s.g.n → ℕ,
      D ∈ components Finset.univ s.hardEdges →
        ((∀ j ∈ D, y j ∈ s.g.L j) ∧
          ∀ e ∈ onSet (zeroEdges s) D, y e.1 ≠ y e.2) := by
    intro D
    by_cases hD : D ∈ components Finset.univ s.hardEdges
    · obtain ⟨y, hy⟩ := exists_good_on_component s hv hη0 hη1 hz hD
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => 0, fun h => absurd h hD⟩
  choose w hw using key
  obtain ⟨x, hxdef⟩ : ∃ x : Fin s.g.n → ℕ, ∀ i, x i = w (cls s i) i :=
    ⟨fun i => w (cls s i) i, fun _ => rfl⟩
  have hxmem : x ∈ Fintype.piFinset s.g.L := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [hxdef i]
    exact (hw (cls s i) (cls_mem_components s i)).1 i (mem_cls_self s i)
  have hxzero : ∀ e ∈ zeroEdges s, x e.1 ≠ x e.2 := by
    intro e he
    have hhard : e ∈ s.hardEdges := zero_subset_hard s hη0 he
    have hadj : adjacent s.hardEdges e.1 e.2 := Or.inl hhard
    have hcl : cls s e.1 = cls s e.2 :=
      cls_eq_of_reach s (Relation.ReflTransGen.single hadj)
    have h1 : e.1 ∈ cls s e.1 := mem_cls_self s e.1
    have h2 : e.2 ∈ cls s e.1 := by
      rw [hcl]
      exact mem_cls_self s e.2
    have hmem : e ∈ onSet (zeroEdges s) (cls s e.1) :=
      Finset.mem_filter.mpr ⟨he, h1, h2⟩
    have hne := (hw (cls s e.1) (cls_mem_components s e.1)).2 e hmem
    rw [hxdef e.1, hxdef e.2, ← hcl]
    exact hne
  -- The weight of `x` is a product of positive factors.
  have hweight : 0 < s.g.edgeWeight x := by
    show 0 < ∏ e ∈ s.g.activeEdges, if x e.1 = x e.2 then s.g.β e.1 e.2 else 1
    refine Finset.prod_pos ?_
    intro e he
    by_cases hmono : x e.1 = x e.2
    · rw [if_pos hmono]
      rcases lt_or_eq_of_le (beta_nonneg_of_active hv.1 he) with h | h
      · exact h
      · exact absurd hmono (hxzero e (mem_zeroEdges.mpr ⟨he, h.symm⟩))
    · rw [if_neg hmono]
      exact zero_lt_one
  -- `Z` is a sum of nonnegative terms containing a positive one.
  show 0 < ∑ y ∈ Fintype.piFinset s.g.L, s.g.edgeWeight y
  refine Finset.sum_pos' ?_ ⟨x, hxmem, hweight⟩
  intro y _
  show 0 ≤ ∏ e ∈ s.g.activeEdges, if y e.1 = y e.2 then s.g.β e.1 e.2 else 1
  refine Finset.prod_nonneg ?_
  intro e he
  by_cases hmono : y e.1 = y e.2
  · rw [if_pos hmono]
    exact beta_nonneg_of_active hv.1 he
  · rw [if_neg hmono]
    exact zero_le_one

/-- **Converse direction of the zero test.** -/
theorem Z_zero_imp_zeroCase (s : Estimator.Setup) (hv : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (h : s.g.Z = 0) : s.zeroCase := by
  by_contra hz
  exact absurd h (Z_pos_of_not_zeroCase s hv hη0 hη1 hz).ne'

/-- **Target (1): the exact zero test.** -/
theorem zero_iff (s : Estimator.Setup) (hv : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) : s.g.Z = 0 ↔ s.zeroCase :=
  ⟨Z_zero_imp_zeroCase s hv hη0 hη1, fun h => zeroCase_imp_Z_zero hv.1 h⟩

end Forest.Est
