import Potts.Model.Defs

/-! # Blank pins in the closed form of the Potts weight

Facts about the closed form `potts` used by the blank-pin telescope
(`Potts.Sampling.EstimatePin`). They do not use the flag representation.

* Private blanks are distinct and avoid every public list, so a blank site
  never lies on a monochromatic edge.
* Pinning the next site `ord k` of the ordering: the states of the residual
  instance `k` with a blank at `ord k` are the states of the residual
  instance `k + 1`, and on them the two weights differ by the factor `lam (ord k)`.
* Blanking a site multiplies the weight by at least `lam v` (`potts_update_blank`);
  summing over the at most `|A v|` public labels gives the conditional lower bound
  `potts_blank_lower`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Public lists of the residual instance `k`: the first `k` sites lose their list. -/
def pinList (A : V → Finset ℕ) (ord : Fin n ≃ V) (k : ℕ) (v : V) : Finset ℕ :=
  if (ord.symm v).val < k then ∅ else A v

/-- Blank probabilities of the residual instance `k`: pinned sites carry `1`. -/
def pinLam (lam : V → ℝ) (ord : Fin n ≃ V) (k : ℕ) (v : V) : ℝ :=
  if (ord.symm v).val < k then 1 else lam v

section Basic

variable {p : ℕ} {A : V → Finset ℕ}

theorem blank_inj_of_eq {u v : V} (h : blank p u = blank p v) : u = v := by
  unfold blank at h
  exact (Fintype.equivFin V).injective (Fin.ext (by omega))

theorem blank_notMem_of (hA : ∀ v, A v ⊆ range p) (u v : V) : blank p u ∉ A v := by
  intro h
  have := mem_range.mp (hA v h)
  unfold blank at this
  omega

theorem mem_states_iff' {x : V → ℕ} :
    x ∈ states A p ↔ ∀ v, x v = blank p v ∨ x v ∈ A v := by
  simp [states, Fintype.mem_piFinset, fullList]

theorem blank_mem_states : (fun v => blank p v) ∈ states A p :=
  mem_states_iff'.mpr fun _ => Or.inl rfl

theorem update_mem_states {y : V → ℕ} (hy : y ∈ states A p) {v : V} {c : ℕ}
    (hc : c = blank p v ∨ c ∈ A v) : Function.update y v c ∈ states A p := by
  rw [mem_states_iff'] at hy ⊢
  intro u
  by_cases hu : u = v
  · subst hu; simpa using hc
  · rw [Function.update_of_ne hu]; exact hy u

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_mono_mk {x : V → ℕ} {u w : V} :
    s(u, w) ∈ mono G x ↔ G.Adj u w ∧ x u = x w := by
  simp [mono, Sym2.lift_mk]

theorem mono_subset_edges (x : V → ℕ) : mono G x ⊆ G.edgeFinset :=
  filter_subset _ _

/-- A site carrying its blank lies on no monochromatic edge. -/
theorem not_mem_mono_of_blank (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    {v : V} (hv : x v = blank p v) {e : Sym2 V} (he : v ∈ e) : e ∉ mono G x := by
  intro hm
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he
  obtain ⟨hadj, hxw⟩ := (mem_mono_mk G).mp hm
  rcases mem_states_iff'.mp hx w with h | h
  · exact hadj.ne (blank_inj_of_eq (hv.symm.trans (hxw.trans h)))
  · exact blank_notMem_of hA v w (hv ▸ hxw ▸ h)

variable (β : Sym2 V → ℝ) (lam : V → ℝ)

theorem potts_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e) (hlam : ∀ v, 0 ≤ lam v)
    (x : V → ℕ) : 0 ≤ potts G β lam A p x := by
  unfold potts
  refine mul_nonneg (mul_nonneg (by split <;> norm_num) (prod_nonneg fun v _ => hlam v))
    (prod_nonneg fun e he => hβ e (mono_subset_edges G x he))

/-- The all-blank state has weight `∏ lam`. -/
theorem potts_blank : potts G β lam A p (fun v => blank p v) = ∏ v, lam v := by
  have hm : mono G (fun v => blank p v) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e using Sym2.ind with
    | h u w =>
      rw [mem_mono_mk] at he
      exact he.1.ne (blank_inj_of_eq he.2)
  have hb : blanks p (fun v : V => blank p v) = univ := by
    ext v; simp [blanks]
  simp [potts, blank_mem_states, hm, hb]

/-- Blanking one site multiplies the weight by at least `lam v`. -/
theorem potts_update_blank (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v)
    {y : V → ℕ} (hy : y ∈ states A p) {v : V} (hv : y v = blank p v) {a : ℕ} (ha : a ∈ A v) :
    lam v * potts G β lam A p (Function.update y v a) ≤ potts G β lam A p y := by
  set x := Function.update y v a with hxdef
  have hav : a ≠ blank p v := fun h => blank_notMem_of hA v v (h ▸ ha)
  have hx : x ∈ states A p := update_mem_states hy (Or.inr ha)
  have hxv : x v = a := by simp [x]
  have hvx : v ∉ blanks p x := by simp [blanks, hxv, hav]
  have hblanks : blanks p y = insert v (blanks p x) := by
    ext u
    by_cases hu : u = v
    · subst hu; simp [blanks, hv]
    · simp [blanks, x, hu]
  have hmono : mono G y ⊆ mono G x := by
    intro e he
    induction e using Sym2.ind with
    | h u w =>
      have he' := (mem_mono_mk G).mp he
      have hu : u ≠ v := fun h =>
        not_mem_mono_of_blank G hA hy hv (h ▸ Sym2.mem_mk_left u w) he
      have hw : w ≠ v := fun h =>
        not_mem_mono_of_blank G hA hy hv (h ▸ Sym2.mem_mk_right u w) he
      rw [mem_mono_mk]
      refine ⟨he'.1, ?_⟩
      simp only [x, Function.update_of_ne hu, Function.update_of_ne hw, he'.2]
  have hβle : ∏ e ∈ mono G x, β e ≤ ∏ e ∈ mono G y, β e := by
    rw [← prod_sdiff hmono]
    have h0 : 0 ≤ ∏ e ∈ mono G y, β e :=
      prod_nonneg fun e he => (hβ e (mono_subset_edges G y he)).1
    have h1 : ∏ e ∈ mono G x \ mono G y, β e ≤ 1 :=
      prod_le_one (fun e he => (hβ e (mono_subset_edges G x (mem_sdiff.mp he).1)).1)
        (fun e he => (hβ e (mono_subset_edges G x (mem_sdiff.mp he).1)).2)
    exact mul_le_of_le_one_left h0 h1
  have hl : 0 ≤ lam v * ∏ u ∈ blanks p x, lam u :=
    mul_nonneg (hlam v) (prod_nonneg fun u _ => hlam u)
  unfold potts
  rw [if_pos hx, if_pos hy, hblanks, prod_insert hvx]
  calc lam v * (1 * (∏ u ∈ blanks p x, lam u) * ∏ e ∈ mono G x, β e)
      = (lam v * ∏ u ∈ blanks p x, lam u) * ∏ e ∈ mono G x, β e := by ring
    _ ≤ (lam v * ∏ u ∈ blanks p x, lam u) * ∏ e ∈ mono G y, β e :=
      mul_le_mul_of_nonneg_left hβle hl
    _ = _ := by ring

/-- Changing the label of `v` from its blank to `a ∈ A v` is a bijection between
the blank fiber and the `a` fiber of the states. -/
theorem sum_update_fiber {v : V} {a : ℕ} (ha : a ∈ A v)
    (f : (V → ℕ) → ℝ) :
    ∑ y ∈ (states A p).filter (fun y => y v = blank p v), f (Function.update y v a) =
      ∑ x ∈ (states A p).filter (fun x => x v = a), f x := by
  refine sum_nbij' (fun y => Function.update y v a) (fun x => Function.update x v (blank p v))
    (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y _ => rfl)
  · obtain ⟨hy, -⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨update_mem_states hy (Or.inr ha), by simp⟩
  · obtain ⟨hx, -⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨update_mem_states hx (Or.inl rfl), by simp⟩
  · obtain ⟨-, hyv⟩ := mem_filter.mp hy
    simp only [Function.update_idem]
    rw [← hyv, Function.update_eq_self]
  · obtain ⟨-, hxv⟩ := mem_filter.mp hx
    simp only [Function.update_idem]
    rw [← hxv, Function.update_eq_self]

/-- Conditional lower bound: the non-blank mass at `v`, times `lam v`, is at most
`|A v|` times the blank mass at `v`. -/
theorem potts_blank_lower (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v) (v : V) :
    lam v * ∑ x ∈ states A p, (if x v = blank p v then 0 else potts G β lam A p x) ≤
      (A v).card * ∑ x ∈ states A p, (if x v = blank p v then potts G β lam A p x else 0) := by
  set f := potts G β lam A p
  set Sb := (states A p).filter (fun y => y v = blank p v)
  have hdec : ∑ x ∈ states A p, (if x v = blank p v then 0 else f x) =
      ∑ a ∈ A v, ∑ y ∈ Sb, f (Function.update y v a) := by
    rw [sum_ite, sum_const_zero, zero_add]
    rw [← sum_fiberwise_of_maps_to (g := fun x => x v) (t := A v) (fun x hx => by
      obtain ⟨hx, hxv⟩ := mem_filter.mp hx
      exact (mem_states_iff'.mp hx v).resolve_left hxv)]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_update_fiber ha, filter_filter]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun hb => blank_notMem_of hA v v ?_, h⟩
      rw [← hb, h]; exact ha
  rw [hdec, mul_sum, ← sum_filter]
  calc ∑ a ∈ A v, lam v * ∑ y ∈ Sb, f (Function.update y v a)
      ≤ ∑ _a ∈ A v, ∑ y ∈ Sb, f y := by
        refine sum_le_sum fun a ha => ?_
        rw [mul_sum]
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hy, hyv⟩ := mem_filter.mp hy
        exact potts_update_blank G β lam hA hβ hlam hy hyv ha
    _ = (A v).card * ∑ y ∈ Sb, f y := by rw [sum_const, nsmul_eq_mul]

end Basic

section Pin

variable {p : ℕ} {A : V → Finset ℕ} (ord : Fin n ≃ V)

theorem pinList_subset (hA : ∀ v, A v ⊆ range p) (k : ℕ) (v : V) :
    pinList A ord k v ⊆ range p := by
  unfold pinList; split
  · exact empty_subset _
  · exact hA v

/-- Pinning `ord k`: the blank states at `ord k` of instance `k` are the states of instance `k+1`. -/
theorem states_pin_succ (k : Fin n) :
    (states (pinList A ord k) p).filter (fun x => x (ord k) = blank p (ord k)) =
      states (pinList A ord (k + 1)) p := by
  have hk : ∀ u : V, (ord.symm u).val = k ↔ u = ord k := fun u =>
    ⟨fun h => by rw [← ord.apply_symm_apply u]; exact congrArg ord (Fin.ext h),
     fun h => by simp [h]⟩
  ext x
  simp only [mem_filter, mem_states_iff', pinList]
  constructor
  · rintro ⟨hx, hxk⟩ u
    by_cases hu : (ord.symm u).val < k
    · rcases hx u with h | h
      · exact Or.inl h
      · simp [hu] at h
    · by_cases hu' : (ord.symm u).val = k
      · left; rw [(hk u).mp hu']; exact hxk
      · rw [if_neg (by omega)]
        have h := hx u
        rw [if_neg hu] at h
        exact h
  · intro hx
    refine ⟨fun u => ?_, ?_⟩
    · rcases hx u with h | h
      · exact Or.inl h
      · right
        by_cases hu : (ord.symm u).val < k + 1
        · simp [hu] at h
        · rw [if_neg (by omega)]; rwa [if_neg hu] at h
    · rcases hx (ord k) with h | h
      · exact h
      · simp at h

theorem states_pin_last : states (pinList A ord n) p = {fun v => blank p v} := by
  ext x
  simp only [mem_states_iff', pinList, (ord.symm _).isLt, if_true, notMem_empty, or_false,
    mem_singleton]
  exact ⟨fun h => funext h, fun h u => h ▸ rfl⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)

theorem potts_pin_succ (k : Fin n) {x : V → ℕ} (hx : x ∈ states (pinList A ord (k + 1)) p) :
    potts G β (pinLam lam ord k) (pinList A ord k) p x =
      lam (ord k) * potts G β (pinLam lam ord (k + 1)) (pinList A ord (k + 1)) p x := by
  have hx' : x ∈ (states (pinList A ord k) p).filter (fun x => x (ord k) = blank p (ord k)) := by
    rw [states_pin_succ]; exact hx
  obtain ⟨hxk, hblank⟩ := mem_filter.mp hx'
  have hvb : ord k ∈ blanks p x := by simp [blanks, hblank]
  unfold potts
  rw [if_pos hxk, if_pos hx, ← mul_prod_erase _ _ hvb,
    ← mul_prod_erase (blanks p x) (pinLam lam ord (k + 1)) hvb]
  have h1 : pinLam lam ord k (ord k) = lam (ord k) := by simp [pinLam]
  have h2 : pinLam lam ord (k + 1) (ord k) = 1 := by simp [pinLam]
  have h3 : ∏ u ∈ (blanks p x).erase (ord k), pinLam lam ord k u =
      ∏ u ∈ (blanks p x).erase (ord k), pinLam lam ord (k + 1) u := by
    refine prod_congr rfl fun u hu => ?_
    have hne : u ≠ ord k := (mem_erase.mp hu).1
    have hne' : (ord.symm u).val ≠ k := fun h =>
      hne (by rw [← ord.apply_symm_apply u]; exact congrArg ord (Fin.ext h))
    simp only [pinLam]
    split_ifs <;> first | rfl | omega
  rw [h1, h2, h3]
  ring

theorem pinLam_last (v : V) : pinLam lam ord n v = 1 := by
  simp [pinLam]

theorem pinLam_pos (hlam : ∀ v, 0 < lam v) (k : ℕ) (v : V) : 0 < pinLam lam ord k v := by
  unfold pinLam; split
  · exact one_pos
  · exact hlam v

end Pin

end

end Potts
