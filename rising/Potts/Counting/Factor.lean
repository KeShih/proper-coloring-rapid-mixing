import Potts.Counting.Remainder

/-! # Factorization of the modified weight over the decomposition

The all-tight tiny components (`TightPart`) with their retained edges form a
degree-list instance: `|A i| = deg i` and every factor is below `η`
(`tight_card_eq_degree`, `tight_factor_lt`). No retained edge joins them to the
remainder, and every other edge between or inside them has modified factor
one. Hence, for every assignment,

  `pw G β' A x = pw_T (x|_T) · pw_R (x|_R)`   (`pw_modFactor_factor`)

and the modified partition function is the product of the partition function
of the all-tight part and that of the remainder (`sum_pw_modFactor_factor`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Tight

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (A : V → Finset ℕ)

/-- The union of the all-tight tiny components. -/
abbrev TightPart : Type _ := {i : V // AllTight G β η A i}

instance : Fintype (TightPart G β η A) := Fintype.ofFinite _

/-- The retained edges inside the all-tight part. -/
def tightGraph : SimpleGraph (TightPart G β η A) where
  Adj u v := (retainedGraph G β η A).Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (retainedGraph G β η A).irrefl h⟩

instance : DecidableRel (tightGraph G β η A).Adj := fun u v =>
  decidable_of_iff ((retainedGraph G β η A).Adj u.1 v.1) Iff.rfl

/-- The (unmodified) factors on the all-tight part. -/
def tightFactor (e : Sym2 (TightPart G β η A)) : ℝ := β (e.map Subtype.val)

/-- The lists on the all-tight part. -/
def tightList (u : TightPart G β η A) : Finset ℕ := A u.1

variable {G β η A}

@[simp] theorem tightGraph_adj {u v : TightPart G β η A} :
    (tightGraph G β η A).Adj u v ↔ (retainedGraph G β η A).Adj u.1 v.1 := Iff.rfl

@[simp] theorem tightFactor_mk (u v : TightPart G β η A) :
    tightFactor G β η A s(u, v) = β s(u.1, v.1) := rfl

/-- The all-tight part is a degree-list instance. -/
theorem tight_card_eq_degree (u : TightPart G β η A) :
    (tightList G β η A u).card = (tightGraph G β η A).degree u := by
  rw [tightList, card_eq_retained_degree u.2, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    tightGraph_adj]
  constructor
  · intro hw
    exact ⟨⟨w, (allTight_of_retained u.2 hw).1⟩, hw, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv

/-- Every factor of the all-tight part is below `η`. -/
theorem tight_factor_lt {u v : TightPart G β η A} (h : (tightGraph G β η A).Adj u v) :
    tightFactor G β η A s(u, v) < η := by
  rw [tightFactor_mk]
  exact retained_factor_lt (G := G) (β := β) (η := η) (A := A) u.2 h

theorem tight_factor_mem_Icc (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ (tightGraph G β η A).edgeFinset,
      0 ≤ tightFactor G β η A e ∧ tightFactor G β η A e ≤ 1 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (retainedGraph G β η A).Adj u.1 v.1 := by simpa using he
    rw [tightFactor_mk]
    exact hβ _ (by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv.1)

/-- Assignment-wise factorization of the modified weight. -/
theorem pw_modFactor_factor (x : V → ℕ) :
    pw G (modFactor G β η A) A x =
      pw (tightGraph G β η A) (tightFactor G β η A) (tightList G β η A) (fun u => x u.1) *
        pw (remGraph G β η A) (remFactor G β η A) (remList G β η A) (fun u => x u.1) := by
  classical
  set xT : TightPart G β η A → ℕ := fun u => x u.1
  set xR : Rem G β η A → ℕ := fun u => x u.1
  set ST := (mono (tightGraph G β η A) xT).image (Sym2.map Subtype.val)
  set SR := (mono (remGraph G β η A) xR).image (Sym2.map Subtype.val)
  have hinjT : Set.InjOn (Sym2.map (Subtype.val : TightPart G β η A → V))
      (mono (tightGraph G β η A) xT : Set (Sym2 (TightPart G β η A))) :=
    (Sym2.map.injective Subtype.val_injective).injOn
  have hinjR : Set.InjOn (Sym2.map (Subtype.val : Rem G β η A → V))
      (mono (remGraph G β η A) xR : Set (Sym2 (Rem G β η A))) :=
    (Sym2.map.injective Subtype.val_injective).injOn
  -- the two image sets are monochromatic edges of `G`
  have hST : ST ⊆ mono G x := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ u v =>
      rw [mem_mono_mk] at he'
      rw [Sym2.map_mk, mem_mono_mk]
      exact ⟨he'.1.1, he'.2⟩
  have hSR : SR ⊆ mono G x := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ u v =>
      rw [mem_mono_mk] at he'
      rw [Sym2.map_mk, mem_mono_mk]
      exact ⟨he'.1, he'.2⟩
  have hdisj : Disjoint ST SR := by
    rw [Finset.disjoint_left]
    intro e heT heR
    obtain ⟨e1, -, rfl⟩ := mem_image.1 heT
    obtain ⟨e2, -, he2⟩ := mem_image.1 heR
    induction e1 using Sym2.ind with
    | _ u v =>
      induction e2 using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.map_mk] at he2
        have hmem : u.1 ∈ s(a.1, b.1) := he2 ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 hmem with h | h
        · exact a.2 (h ▸ u.2)
        · exact b.2 (h ▸ u.2)
  -- every other monochromatic edge has modified factor one
  have hone : ∀ e ∈ mono G x, e ∉ ST ∪ SR → modFactor G β η A e = 1 := by
    intro e he hnot
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_mono_mk] at he
      have hrem : s(a, b) ∈ removedEdges G β η A := by
        by_contra hR
        have hret : (retainedGraph G β η A).Adj a b := ⟨he.1, hR⟩
        by_cases ha : AllTight G β η A a
        · have hb := (allTight_of_retained ha hret).1
          apply hnot
          refine mem_union_left _ (mem_image.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
          exact mem_mono_mk.2 ⟨hret, he.2⟩
        · by_cases hb : AllTight G β η A b
          · exact ha (allTight_of_retained hb hret.symm).1
          · apply hnot
            refine mem_union_right _ (mem_image.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
            exact mem_mono_mk.2 ⟨he.1, he.2⟩
      exact if_pos hrem
  have hprod : ∏ e ∈ mono G x, modFactor G β η A e =
      (∏ e ∈ mono (tightGraph G β η A) xT, tightFactor G β η A e) *
        ∏ e ∈ mono (remGraph G β η A) xR, remFactor G β η A e := by
    rw [← prod_subset (union_subset hST hSR) hone, prod_union hdisj, prod_image hinjT,
      prod_image hinjR]
    congr 1
    refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_mono_mk] at he
      rw [Sym2.map_mk, tightFactor_mk]
      exact if_neg he.1.2
  have hind : (x ∈ Fintype.piFinset A) ↔
      (xT ∈ Fintype.piFinset (tightList G β η A) ∧ xR ∈ Fintype.piFinset (remList G β η A)) := by
    simp only [Fintype.mem_piFinset, tightList, remList, xT, xR]
    constructor
    · intro h; exact ⟨fun u => h u.1, fun u => h u.1⟩
    · rintro ⟨hT, hR⟩ i
      by_cases hi : AllTight G β η A i
      · exact hT ⟨i, hi⟩
      · exact hR ⟨i, hi⟩
  unfold pw
  rw [hprod]
  by_cases hx : x ∈ Fintype.piFinset A
  · obtain ⟨hT, hR⟩ := hind.1 hx
    rw [if_pos hx, if_pos hT, if_pos hR]
    ring
  · rw [if_neg hx]
    by_cases hT : xT ∈ Fintype.piFinset (tightList G β η A)
    · rw [if_neg (fun hR => hx (hind.2 ⟨hT, hR⟩))]
      ring
    · rw [if_neg hT]
      ring

/-- The modified partition function factors over the all-tight part and the remainder. -/
theorem sum_pw_modFactor_factor :
    ∑ x ∈ Fintype.piFinset A, pw G (modFactor G β η A) A x =
      (∑ y ∈ Fintype.piFinset (tightList G β η A),
          pw (tightGraph G β η A) (tightFactor G β η A) (tightList G β η A) y) *
        ∑ z ∈ Fintype.piFinset (remList G β η A),
          pw (remGraph G β η A) (remFactor G β η A) (remList G β η A) z := by
  classical
  rw [sum_mul_sum, ← sum_product']
  simp_rw [pw_modFactor_factor]
  refine sum_nbij' (fun x => ((fun u => x u.1), (fun u => x u.1)))
    (fun q i => if h : AllTight G β η A i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    simp only [mem_product, Fintype.mem_piFinset, tightList, remList]
    exact ⟨fun u => hx u.1, fun u => hx u.1⟩
  · intro q hq
    simp only [mem_product, Fintype.mem_piFinset, tightList, remList] at hq
    simp only [Fintype.mem_piFinset]
    intro i
    by_cases hi : AllTight G β η A i
    · rw [dif_pos hi]; exact hq.1 ⟨i, hi⟩
    · rw [dif_neg hi]; exact hq.2 ⟨i, hi⟩
  · intro x _
    funext i
    by_cases hi : AllTight G β η A i
    · simp [hi]
    · simp [hi]
  · intro q _
    ext u
    · simp [u.2]
    · simp [u.2]
  · intro x _
    rfl

/-- **Decomposition of the partition function**: with `Z_T` the all-tight
(degree-list) part and `Z_R` the remainder,
`(1 - 2 m η) Z_T Z_R ≤ Z ≤ Z_T Z_R`. -/
theorem partition_decomposition (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 ≤ η) :
    (1 - 2 * G.edgeFinset.card * η) *
        ((∑ y ∈ Fintype.piFinset (tightList G β η A),
            pw (tightGraph G β η A) (tightFactor G β η A) (tightList G β η A) y) *
          ∑ z ∈ Fintype.piFinset (remList G β η A),
            pw (remGraph G β η A) (remFactor G β η A) (remList G β η A) z) ≤
        ∑ x ∈ Fintype.piFinset A, pw G β A x ∧
      ∑ x ∈ Fintype.piFinset A, pw G β A x ≤
        (∑ y ∈ Fintype.piFinset (tightList G β η A),
            pw (tightGraph G β η A) (tightFactor G β η A) (tightList G β η A) y) *
          ∑ z ∈ Fintype.piFinset (remList G β η A),
            pw (remGraph G β η A) (remFactor G β η A) (remList G β η A) z := by
  rw [← sum_pw_modFactor_factor]
  exact sum_pw_bounds hβ hspare hη _

end Tight

end

end Potts.Counting
