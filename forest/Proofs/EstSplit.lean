import Proofs.EstZero

/-!
# Est: the separation of the partition function over parts (§11, `eq:separate`)

Pure `Finset` algebra: a partition function `pfOn` supported on a vertex set `V`
factors as a product over parts once no edge of `onSet E V` crosses a part.
Nothing here is about colourings, hardness or the estimator.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ## The weight of one assignment on a vertex set -/

/-- The edge product of `w` under the assignment `x`, over the edges inside `V`. -/
def pf_wt {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (V : Finset (Fin n)) (x : Fin n → ℕ) : ℚ :=
  ∏ e ∈ onSet E V, w e (x e.1) (x e.2)

/-- A partition function supported on a vertex set `V`: coordinates outside `V`
are pinned to the dummy value `0`, following the convention of `Setup.proper`. -/
def pfOn {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (V : Finset (Fin n)) : ℚ :=
  ∑ x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)),
    ∏ e ∈ onSet E V, w e (x e.1) (x e.2)

theorem pf_pfOn_eq {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (V : Finset (Fin n)) :
    pfOn Lst E w V =
      ∑ x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)),
        pf_wt E w V x := rfl

/-! ## Membership in `onSet` -/

theorem pf_mem_onSet {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (e : Fin n × Fin n) : e ∈ onSet E S ↔ e ∈ E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp only [onSet, Finset.mem_filter]

theorem pf_onSet_subset {n : ℕ} (E : Finset (Fin n × Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : onSet E S ⊆ onSet E T := by
  intro e he
  obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet E S e).mp he
  exact (pf_mem_onSet E T e).mpr ⟨heE, h h1, h h2⟩

theorem pf_onSet_empty {n : ℕ} (E : Finset (Fin n × Fin n)) :
    onSet E (∅ : Finset (Fin n)) = ∅ := by
  ext e
  simp only [pf_mem_onSet, Finset.notMem_empty, and_false]

theorem pf_onSet_univ {n : ℕ} (E : Finset (Fin n × Fin n)) :
    onSet E (Finset.univ : Finset (Fin n)) = E := by
  ext e
  simp only [pf_mem_onSet, Finset.mem_univ, and_true]

/-- Under `hcross`, the edges inside `V` split into those inside `S` and those
inside `V \ S`. -/
theorem pf_onSet_union {n : ℕ} (E : Finset (Fin n × Fin n)) {V S : Finset (Fin n)}
    (hS : S ⊆ V) (hcross : ∀ e ∈ onSet E V, (e.1 ∈ S ↔ e.2 ∈ S)) :
    onSet E V = onSet E S ∪ onSet E (V \ S) := by
  ext e
  rw [Finset.mem_union, pf_mem_onSet, pf_mem_onSet, pf_mem_onSet]
  constructor
  · rintro ⟨heE, h1, h2⟩
    have hmem : e ∈ onSet E V := (pf_mem_onSet E V e).mpr ⟨heE, h1, h2⟩
    by_cases hs : e.1 ∈ S
    · exact Or.inl ⟨heE, hs, (hcross e hmem).mp hs⟩
    · refine Or.inr ⟨heE, Finset.mem_sdiff.mpr ⟨h1, hs⟩, Finset.mem_sdiff.mpr ⟨h2, ?_⟩⟩
      intro h2s
      exact hs ((hcross e hmem).mpr h2s)
  · rintro (⟨heE, h1, h2⟩ | ⟨heE, h1, h2⟩)
    · exact ⟨heE, hS h1, hS h2⟩
    · exact ⟨heE, (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩

theorem pf_onSet_disjoint {n : ℕ} (E : Finset (Fin n × Fin n)) (S V : Finset (Fin n)) :
    Disjoint (onSet E S) (onSet E (V \ S)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  have h1 := (pf_mem_onSet E S e).mp he
  have h2 := (pf_mem_onSet E (V \ S) e).mp he'
  exact (Finset.mem_sdiff.mp h2.2.1).2 h1.2.1

/-- Only the values of `x` on `S` enter the edge product over `onSet E S`. -/
theorem pf_prod_congr {n : ℕ} (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (S : Finset (Fin n)) (x y : Fin n → ℕ)
    (h : ∀ i ∈ S, x i = y i) : pf_wt E w S x = pf_wt E w S y := by
  refine Finset.prod_congr rfl ?_
  intro e he
  obtain ⟨_, h1, h2⟩ := (pf_mem_onSet E S e).mp he
  rw [h _ h1, h _ h2]

/-! ## The splitting of an assignment -/

/-- The `S`-part of `x`: `x` on `S`, the dummy `0` elsewhere. -/
def pf_lo {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if i ∈ S then x i else 0

/-- The complementary part of `x`: the dummy `0` on `S`, `x` elsewhere. -/
def pf_hi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if i ∈ S then 0 else x i

/-- Merge a pair of assignments along `S`. -/
def pf_mrg {n : ℕ} (S : Finset (Fin n)) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Fin n → ℕ :=
  fun i => if i ∈ S then p.1 i else p.2 i

theorem pf_lo_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) {i : Fin n} (hi : i ∈ S) :
    pf_lo S x i = x i := by
  unfold pf_lo; rw [if_pos hi]

theorem pf_lo_notMem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) {i : Fin n} (hi : i ∉ S) :
    pf_lo S x i = 0 := by
  unfold pf_lo; rw [if_neg hi]

theorem pf_hi_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) {i : Fin n} (hi : i ∈ S) :
    pf_hi S x i = 0 := by
  unfold pf_hi; rw [if_pos hi]

theorem pf_hi_notMem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) {i : Fin n} (hi : i ∉ S) :
    pf_hi S x i = x i := by
  unfold pf_hi; rw [if_neg hi]

theorem pf_mrg_mem_eq {n : ℕ} (S : Finset (Fin n)) (p : (Fin n → ℕ) × (Fin n → ℕ))
    {i : Fin n} (hi : i ∈ S) : pf_mrg S p i = p.1 i := by
  unfold pf_mrg; rw [if_pos hi]

theorem pf_mrg_notMem_eq {n : ℕ} (S : Finset (Fin n)) (p : (Fin n → ℕ) × (Fin n → ℕ))
    {i : Fin n} (hi : i ∉ S) : pf_mrg S p i = p.2 i := by
  unfold pf_mrg; rw [if_neg hi]

/-- Outside the support the index set pins every assignment to the dummy `0`. -/
theorem pf_eq_zero_of_notMem {n : ℕ} (Lst : Fin n → Finset ℕ) (V : Finset (Fin n))
    {x : Fin n → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)))
    {i : Fin n} (hi : i ∉ V) : x i = 0 := by
  have h := Fintype.mem_piFinset.mp hx i
  rw [if_neg hi] at h
  exact Finset.mem_singleton.mp h

theorem pf_mem_of_mem {n : ℕ} (Lst : Fin n → Finset ℕ) (V : Finset (Fin n))
    {x : Fin n → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)))
    {i : Fin n} (hi : i ∈ V) : x i ∈ Lst i := by
  have h := Fintype.mem_piFinset.mp hx i
  rwa [if_pos hi] at h

theorem pf_lo_mem_piFinset {n : ℕ} (Lst : Fin n → Finset ℕ) {V S : Finset (Fin n)}
    (hS : S ⊆ V) {x : Fin n → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ))) :
    pf_lo S x ∈ Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)) := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, pf_lo_mem S x hi]
    exact pf_mem_of_mem Lst V hx (hS hi)
  · rw [if_neg hi, pf_lo_notMem S x hi]
    exact Finset.mem_singleton_self 0

theorem pf_hi_mem_piFinset {n : ℕ} (Lst : Fin n → Finset ℕ) {V S : Finset (Fin n)}
    {x : Fin n → ℕ}
    (hx : x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ))) :
    pf_hi S x ∈
      Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ)) := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ V \ S
  · obtain ⟨hiV, hiS⟩ := Finset.mem_sdiff.mp hi
    rw [if_pos hi, pf_hi_notMem S x hiS]
    exact pf_mem_of_mem Lst V hx hiV
  · rw [if_neg hi]
    by_cases hiS : i ∈ S
    · rw [pf_hi_mem S x hiS]; exact Finset.mem_singleton_self 0
    · have hiV : i ∉ V := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiS⟩)
      rw [pf_hi_notMem S x hiS, pf_eq_zero_of_notMem Lst V hx hiV]
      exact Finset.mem_singleton_self 0

theorem pf_mrg_mem_piFinset {n : ℕ} (Lst : Fin n → Finset ℕ) {V S : Finset (Fin n)}
    (hS : S ⊆ V) {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (h1 : p.1 ∈ Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)))
    (h2 : p.2 ∈ Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ))) :
    pf_mrg S p ∈
      Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)) := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ S
  · rw [if_pos (hS hi), pf_mrg_mem_eq S p hi]
    have h := Fintype.mem_piFinset.mp h1 i
    rwa [if_pos hi] at h
  · rw [pf_mrg_notMem_eq S p hi]
    by_cases hiV : i ∈ V
    · rw [if_pos hiV]
      have h := Fintype.mem_piFinset.mp h2 i
      rwa [if_pos (Finset.mem_sdiff.mpr ⟨hiV, hi⟩)] at h
    · rw [if_neg hiV]
      have hns : i ∉ V \ S := fun h => hiV (Finset.mem_sdiff.mp h).1
      have h := Fintype.mem_piFinset.mp h2 i
      rwa [if_neg hns] at h

theorem pf_mrg_lo_hi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) :
    pf_mrg S (pf_lo S x, pf_hi S x) = x := by
  funext i
  by_cases hi : i ∈ S
  · rw [pf_mrg_mem_eq S _ hi]; exact pf_lo_mem S x hi
  · rw [pf_mrg_notMem_eq S _ hi]; exact pf_hi_notMem S x hi

theorem pf_lo_mrg {n : ℕ} (Lst : Fin n → Finset ℕ) {S : Finset (Fin n)}
    {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (h1 : p.1 ∈ Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ))) :
    pf_lo S (pf_mrg S p) = p.1 := by
  funext i
  by_cases hi : i ∈ S
  · rw [pf_lo_mem S _ hi, pf_mrg_mem_eq S p hi]
  · rw [pf_lo_notMem S _ hi]
    have h := Fintype.mem_piFinset.mp h1 i
    rw [if_neg hi] at h
    exact (Finset.mem_singleton.mp h).symm

theorem pf_hi_mrg {n : ℕ} (Lst : Fin n → Finset ℕ) {V S : Finset (Fin n)}
    {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (h2 : p.2 ∈ Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ))) :
    pf_hi S (pf_mrg S p) = p.2 := by
  funext i
  by_cases hi : i ∈ S
  · rw [pf_hi_mem S _ hi]
    have hns : i ∉ V \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
    have h := Fintype.mem_piFinset.mp h2 i
    rw [if_neg hns] at h
    exact (Finset.mem_singleton.mp h).symm
  · rw [pf_hi_notMem S _ hi, pf_mrg_notMem_eq S p hi]

/-! ## Splitting off a part -/

/-- The weight of `x` on `V` is the product of the weights of its two parts. -/
theorem pf_wt_split {n : ℕ} (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) {V S : Finset (Fin n)} (hS : S ⊆ V)
    (hcross : ∀ e ∈ onSet E V, (e.1 ∈ S ↔ e.2 ∈ S)) (x : Fin n → ℕ) :
    pf_wt E w V x = pf_wt E w S (pf_lo S x) * pf_wt E w (V \ S) (pf_hi S x) := by
  have hU : onSet E V = onSet E S ∪ onSet E (V \ S) := pf_onSet_union E hS hcross
  have hD : Disjoint (onSet E S) (onSet E (V \ S)) := pf_onSet_disjoint E S V
  have hsplit : pf_wt E w V x = pf_wt E w S x * pf_wt E w (V \ S) x := by
    unfold pf_wt
    rw [hU, Finset.prod_union hD]
  rw [hsplit]
  congr 1
  · exact pf_prod_congr E w S x (pf_lo S x) (fun i hi => (pf_lo_mem S x hi).symm)
  · refine pf_prod_congr E w (V \ S) x (pf_hi S x) (fun i hi => ?_)
    exact (pf_hi_notMem S x (Finset.mem_sdiff.mp hi).2).symm

theorem pf_split_sum {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) {V S : Finset (Fin n)} (hS : S ⊆ V)
    (hcross : ∀ e ∈ onSet E V, (e.1 ∈ S ↔ e.2 ∈ S)) :
    (∑ x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)),
        pf_wt E w V x)
      = ∑ p ∈ (Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)))
          ×ˢ (Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ))),
          pf_wt E w S p.1 * pf_wt E w (V \ S) p.2 := by
  refine Finset.sum_nbij' (fun x => (pf_lo S x, pf_hi S x)) (fun p => pf_mrg S p)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr
      ⟨pf_lo_mem_piFinset Lst hS hx, pf_hi_mem_piFinset Lst hx⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact pf_mrg_mem_piFinset Lst hS h1 h2
  · intro x _
    exact pf_mrg_lo_hi S x
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Prod.ext (pf_lo_mrg Lst h1) (pf_hi_mrg Lst h2)
  · intro x _
    exact pf_wt_split E w hS hcross x

/-- **Splitting off a part** (§11, `eq:separate`).  If no edge inside `V` has
exactly one endpoint in `S`, then the partition function on `V` is the product of
the partition functions on `S` and on `V \ S`. -/
theorem pfOn_split {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) {V S : Finset (Fin n)} (hS : S ⊆ V)
    (hcross : ∀ e ∈ onSet E V, (e.1 ∈ S ↔ e.2 ∈ S)) :
    pfOn Lst E w V = pfOn Lst E w S * pfOn Lst E w (V \ S) := by
  calc pfOn Lst E w V
      = ∑ x ∈ Fintype.piFinset (fun i => if i ∈ V then Lst i else ({0} : Finset ℕ)),
          pf_wt E w V x := pf_pfOn_eq Lst E w V
    _ = ∑ p ∈ (Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)))
          ×ˢ (Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ))),
          pf_wt E w S p.1 * pf_wt E w (V \ S) p.2 := pf_split_sum Lst E w hS hcross
    _ = ∑ a ∈ Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)),
          ∑ b ∈ Fintype.piFinset (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ)),
          pf_wt E w S a * pf_wt E w (V \ S) b :=
        Finset.sum_product' _ _ (fun a b => pf_wt E w S a * pf_wt E w (V \ S) b)
    _ = (∑ a ∈ Fintype.piFinset (fun i => if i ∈ S then Lst i else ({0} : Finset ℕ)),
            pf_wt E w S a)
          * ∑ b ∈ Fintype.piFinset
              (fun i => if i ∈ V \ S then Lst i else ({0} : Finset ℕ)),
            pf_wt E w (V \ S) b := (Finset.sum_mul_sum _ _ _ _).symm
    _ = pfOn Lst E w S * pfOn Lst E w (V \ S) := by
        rw [pf_pfOn_eq Lst E w S, pf_pfOn_eq Lst E w (V \ S)]

/-! ## The empty part -/

theorem pf_pfOn_empty {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) : pfOn Lst E w ∅ = 1 := by
  have hcard :
      (Fintype.piFinset
        (fun i : Fin n => if i ∈ (∅ : Finset (Fin n)) then Lst i
          else ({0} : Finset ℕ))).card = 1 := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_eq_one ?_
    intro i _
    rw [if_neg (Finset.notMem_empty i)]
    exact Finset.card_singleton 0
  unfold pfOn
  rw [pf_onSet_empty E]
  simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  norm_num

/-! ## Iterating over a family of parts -/

/-- **The product formula over a family of parts.**  If the parts of `P` are
pairwise disjoint and no edge inside their union crosses any part, the partition
function on the union is the product of the parts' partition functions. -/
theorem pfOn_biUnion {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (P : Finset (Finset (Fin n)))
    (hdisj : (↑P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcross : ∀ S ∈ P, ∀ e ∈ onSet E (P.biUnion id), (e.1 ∈ S ↔ e.2 ∈ S)) :
    pfOn Lst E w (P.biUnion id) = ∏ S ∈ P, pfOn Lst E w S := by
  induction P using Finset.induction_on with
  | empty =>
      have h : (∅ : Finset (Finset (Fin n))).biUnion id = ∅ := Finset.biUnion_empty
      rw [h, Finset.prod_empty]
      exact pf_pfOn_empty Lst E w
  | insert T P hT ih =>
      have hTsub : T ⊆ (insert T P).biUnion id := by
        intro i hi
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_self T P, hi⟩
      have hPsub : P.biUnion id ⊆ (insert T P).biUnion id := by
        intro i hi
        obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_insert_of_mem hS, hiS⟩
      -- the inserted part is disjoint from each of the others
      have hTdisj : ∀ i ∈ T, i ∉ P.biUnion id := by
        intro i hi hmem
        obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hmem
        have hne : T ≠ S := fun h => hT (h ▸ hS)
        have := hdisj (Finset.mem_insert_self T P) (Finset.mem_insert_of_mem hS) hne
        exact (Finset.disjoint_left.mp this) hi hiS
      have hsdiff : (insert T P).biUnion id \ T = P.biUnion id := by
        ext i
        rw [Finset.mem_sdiff]
        constructor
        · rintro ⟨hi, hiT⟩
          obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
          rcases Finset.mem_insert.mp hS with h | h
          · exact absurd (h ▸ hiS) hiT
          · exact Finset.mem_biUnion.mpr ⟨S, h, hiS⟩
        · intro hi
          refine ⟨hPsub hi, ?_⟩
          intro hiT
          exact hTdisj i hiT hi
      have hsplit := pfOn_split Lst E w (V := (insert T P).biUnion id) (S := T) hTsub
        (hcross T (Finset.mem_insert_self T P))
      rw [hsdiff] at hsplit
      have hdisj' : (↑P : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hdisj.subset (by
          intro S hS
          exact Finset.mem_insert_of_mem hS)
      have hcross' : ∀ S ∈ P, ∀ e ∈ onSet E (P.biUnion id), (e.1 ∈ S ↔ e.2 ∈ S) := by
        intro S hS e he
        exact hcross S (Finset.mem_insert_of_mem hS) e
          (pf_onSet_subset E hPsub he)
      rw [hsplit, ih hdisj' hcross', Finset.prod_insert hT]

/-! ## The bridge to the target -/

/-- `Z` is the partition function supported on all of `Fin g.n`. -/
theorem Z_eq_pfOn (g : CountInput) :
    g.Z = pfOn g.L g.activeEdges
      (fun e a b => if a = b then g.β e.1 e.2 else 1) Finset.univ := by
  have hL : (fun i => if i ∈ (Finset.univ : Finset (Fin g.n)) then g.L i
      else ({0} : Finset ℕ)) = g.L := by
    funext i
    rw [if_pos (Finset.mem_univ i)]
  unfold pfOn CountInput.Z CountInput.edgeWeight
  rw [pf_onSet_univ g.activeEdges, hL]

/-! ## Monotonicity in the factors -/

theorem pfOn_le {n : ℕ} (Lst : Fin n → Finset ℕ) (E : Finset (Fin n × Fin n))
    (w w' : Fin n × Fin n → ℕ → ℕ → ℚ) (V : Finset (Fin n))
    (h0 : ∀ e ∈ onSet E V, ∀ a b, 0 ≤ w e a b)
    (h : ∀ e ∈ onSet E V, ∀ a b, w e a b ≤ w' e a b) :
    pfOn Lst E w V ≤ pfOn Lst E w' V := by
  unfold pfOn
  refine Finset.sum_le_sum ?_
  intro x _
  exact Finset.prod_le_prod (fun e he => h0 e he _ _) (fun e he => h e he _ _)

/-! ## A scrap of the loss bound -/

theorem one_sub_sum_le_prod {ι : Type*} (T : Finset ι) (a : ι → ℚ)
    (h0 : ∀ i ∈ T, 0 ≤ a i) (h1 : ∀ i ∈ T, a i ≤ 1) :
    1 - ∑ i ∈ T, a i ≤ ∏ i ∈ T, (1 - a i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
      have h0' : ∀ i ∈ T, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1' : ∀ i ∈ T, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hIH := ih h0' h1'
      have hj0 : 0 ≤ a j := h0 j (Finset.mem_insert_self j T)
      have hj1 : a j ≤ 1 := h1 j (Finset.mem_insert_self j T)
      have hST : 0 ≤ ∑ i ∈ T, a i := Finset.sum_nonneg h0'
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 1 - a j)
        (by linarith : (0:ℚ) ≤ (∏ i ∈ T, (1 - a i)) - (1 - ∑ i ∈ T, a i)),
        mul_nonneg hj0 hST]

end Forest.Est
