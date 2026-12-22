import Potts.Mixing.CondVar
import Potts.Mixing.EdgeProjection

/-! # The family of posterior laws of the finite localization

Input: lists `L v ⊆ range q` and edge factors `B e ∈ [b, 1]` on the edges
of `G`. All laws live on the cube `[q]^V` (`cube q`). A posterior law is
the List Potts weight `pw G β A` where every list `A v` is either `L v`
(a *free* site) or a singleton `{c}` with `c ∈ L v` (a *pin*). With linear
heating, after elapsed time `t` with rounds of length `h`:

* an edge with two free ends (a *free edge*) has factor `min 1 (B e + t)`;
* any other edge of `G` touches a pin and has a factor in
  `[min 1 (B e + h), min 1 (B e + t)]`.

A free edge is *active* at time `t` while `B e + t < 1`. For `t, h > 0` the
edge projection estimate applies to the active edges with `a = t`, masses
`w_i = d_act(i)` at sites with an active edge and `w_i = effSpare_i / t`
otherwise (README correction 1):
`Σ_{e active} Var(E[f | X_e]) ≤ (4 (q - 1) / t) · Var f`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cube `[q]^V`, which contains every list coloring with lists in `range q`. -/
def cube (q : ℕ) : Finset (V → ℕ) := Fintype.piFinset fun _ => range q

/-- Lists of a posterior law: the input list at free sites, one of its labels at pins. -/
def PinLists (L A : V → Finset ℕ) : Prop :=
  ∀ v, A v = L v ∨ ∃ c ∈ L v, A v = {c}

/-- Edges of `G` whose two ends are free. -/
def freeEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L A : V → Finset ℕ) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ ends e, A v = L v

/-- Free edges whose factor is not yet saturated at time `t`. -/
def activeEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L A : V → Finset ℕ)
    (B : Sym2 V → ℝ) (t : ℝ) : Finset (Sym2 V) :=
  (freeEdges G L A).filter fun e => B e + t < 1

/-- The posterior laws after elapsed time `t`, with rounds of length `h`. -/
structure InFamily (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (h t : ℝ) (A : V → Finset ℕ) (β : Sym2 V → ℝ) : Prop where
  lists : PinLists L A
  free : ∀ e ∈ freeEdges G L A, β e = min 1 (B e + t)
  pin : ∀ e ∈ G.edgeFinset, e ∉ freeEdges G L A →
    min 1 (B e + h) ≤ β e ∧ β e ≤ min 1 (B e + t)

theorem mem_ends {e : Sym2 V} {v : V} : v ∈ ends e ↔ v ∈ e := by
  simp [ends]

omit [Fintype V] [DecidableEq V] in
theorem PinLists.subset {L A : V → Finset ℕ} (hA : PinLists L A) (v : V) : A v ⊆ L v := by
  rcases hA v with h | ⟨c, hc, h⟩
  · rw [h]
  · rw [h]; exact singleton_subset_iff.2 hc

omit [Fintype V] [DecidableEq V] in
theorem PinLists.nonempty {L A : V → Finset ℕ} (hL : ∀ v, (L v).Nonempty)
    (hA : PinLists L A) (v : V) : (A v).Nonempty := by
  rcases hA v with h | ⟨c, _, h⟩
  · rw [h]; exact hL v
  · rw [h]; exact singleton_nonempty c

theorem piFinset_subset_cube {q : ℕ} {L : V → Finset ℕ} (hL : ∀ v, L v ⊆ range q)
    {A : V → Finset ℕ} (hA : PinLists L A) : Fintype.piFinset A ⊆ cube q :=
  fun _ hx => Fintype.mem_piFinset.2 fun v =>
    hL v (hA.subset v (Fintype.mem_piFinset.1 hx v))

theorem pw_eq_zero_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    {A : V → Finset ℕ} {x : V → ℕ} (hx : x ∉ Fintype.piFinset A) : pw G β A x = 0 := by
  simp [pw, hx]

theorem pw_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {β : Sym2 V → ℝ}
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e) (A : V → Finset ℕ) (x : V → ℕ) : 0 ≤ pw G β A x := by
  unfold pw
  refine mul_nonneg (by split <;> norm_num) (prod_nonneg fun e he => hβ e ?_)
  exact (mem_filter.1 he).1

theorem pw_pos (G : SimpleGraph V) [DecidableRel G.Adj] {β : Sym2 V → ℝ}
    (hβ : ∀ e ∈ G.edgeFinset, 0 < β e) {A : V → Finset ℕ} {x : V → ℕ}
    (hx : x ∈ Fintype.piFinset A) : 0 < pw G β A x := by
  unfold pw
  rw [if_pos hx, one_mul]
  exact prod_pos fun e he => hβ e (mem_filter.1 he).1

section Bounds

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ}
  {h t : ℝ} {A : V → Finset ℕ} {β : Sym2 V → ℝ}

/-- Every factor of a posterior law lies between the input factor and `1`. -/
theorem InFamily.bounds (hF : InFamily G L B h t A β) (hB : ∀ e ∈ G.edgeFinset, B e ≤ 1)
    (hh : 0 ≤ h) (ht : 0 ≤ t) : ∀ e ∈ G.edgeFinset, B e ≤ β e ∧ β e ≤ 1 := by
  intro e he
  by_cases hf : e ∈ freeEdges G L A
  · rw [hF.free e hf]
    exact ⟨le_min (hB e he) (by linarith), min_le_left _ _⟩
  · obtain ⟨h1, h2⟩ := hF.pin e he hf
    exact ⟨(le_min (hB e he) (by linarith)).trans h1, h2.trans (min_le_left _ _)⟩

/-- Conditioning on single edges, summed over a set of `k` edges, costs at most
`k` variances. -/
theorem sum_edge_cvar_le_card {Ω : Finset (V → ℕ)} {π : (V → ℕ) → ℝ}
    (hπ : ∀ x ∈ Ω, 0 ≤ π x) (E : Finset (Sym2 V)) (f : (V → ℕ) → ℝ) :
    ∑ e ∈ E, cvar Ω π (condE Ω π f (ends e)) ∅ ≤ (E.card : ℝ) * cvar Ω π f ∅ := by
  calc ∑ e ∈ E, cvar Ω π (condE Ω π f (ends e)) ∅ ≤ ∑ _e ∈ E, cvar Ω π f ∅ :=
        sum_le_sum fun e _ => by
          have h1 := cvar_empty_eq f (U := ends e) hπ
          have h2 := cvar_nonneg Ω π f (ends e) hπ
          linarith
    _ = (E.card : ℝ) * cvar Ω π f ∅ := by rw [sum_const, nsmul_eq_mul]

/-- The edge projection estimate for the posterior laws at a positive time. -/
theorem sum_edge_cvar_le_proj {q : ℕ} (hL : ∀ v, L v ⊆ range q) {b : ℝ} (hb : 0 < b)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    (hh : 0 < h) (ht : 0 < t) (hF : InFamily G L B h t A β) (f : (V → ℕ) → ℝ) :
    ∑ e ∈ activeEdges G L A B t,
        cvar (cube q) (pw G β A) (condE (cube q) (pw G β A) f (ends e)) ∅ ≤
      4 * ((q : ℝ) - 1) / t * cvar (cube q) (pw G β A) f ∅ := by
  set E := activeEdges G L A B t with hEdef
  have hBd := hF.bounds (fun e he => (hB e he).2) hh.le ht.le
  have hβpos : ∀ e ∈ G.edgeFinset, 0 < β e := fun e he =>
    lt_of_lt_of_le (hb.trans_le (hB e he).1) (hBd e he).1
  have hβ' : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1 := fun e he => ⟨hβpos e he, (hBd e he).2⟩
  have hA : ∀ v, A v ⊆ range q := fun v => (hF.lists.subset v).trans (hL v)
  have hEfree : ∀ e ∈ E, e ∈ freeEdges G L A := fun e he => (mem_filter.1 he).1
  have hEsub : E ⊆ G.edgeFinset := fun e he => (mem_filter.1 (hEfree e he)).1
  -- the factor of an active edge
  have hEβ : ∀ e ∈ E, β e = B e + t := by
    intro e he
    rw [hF.free e (hEfree e he)]
    exact min_eq_right (mem_filter.1 he).2.le
  -- every incident factor moved strictly unless the input factor is one
  have hmove : ∀ e ∈ G.edgeFinset, B e < 1 → B e < β e := by
    intro e he hB1
    by_cases hf : e ∈ freeEdges G L A
    · rw [hF.free e hf]; exact lt_min hB1 (by linarith)
    · exact (lt_min hB1 (by linarith)).trans_le (hF.pin e he hf).1
  -- the effective spare at a free site
  have hspl : ∀ i, A i = L i → effSpare G β A i =
      (((L i).card : ℝ) - ∑ e ∈ G.incidenceFinset i, (1 - B e)) +
        ∑ e ∈ G.incidenceFinset i, (β e - B e) := by
    intro i hi
    unfold effSpare
    rw [hi]
    have : ∀ e ∈ G.incidenceFinset i, 1 - β e = (1 - B e) - (β e - B e) := fun _ _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    ring
  have hinc : ∀ i, (G.incidenceFinset i).filter (· ∈ E) = E.filter (i ∈ ·) := by
    intro i
    ext e
    simp only [mem_filter, SimpleGraph.incidenceFinset_eq_filter]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨hEsub h2, h1⟩, h2⟩
  have hinc_sub : ∀ i, G.incidenceFinset i ⊆ G.edgeFinset := fun i =>
    SimpleGraph.incidenceFinset_subset G i
  have hsum_ge : ∀ i, (t * edgeDeg E i : ℝ) ≤ ∑ e ∈ G.incidenceFinset i, (β e - B e) := by
    intro i
    rw [← sum_filter_add_sum_filter_not (G.incidenceFinset i) (· ∈ E), hinc i]
    have h1 : ∑ e ∈ E.filter (i ∈ ·), (β e - B e) = t * edgeDeg E i := by
      rw [sum_congr rfl (g := fun _ => t) fun e he => by
          simp only [hEβ e (mem_filter.1 he).1]; ring, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    have h2 : 0 ≤ ∑ e ∈ (G.incidenceFinset i).filter (fun e => e ∉ E), (β e - B e) :=
      sum_nonneg fun e he => sub_nonneg.2 (hBd e (hinc_sub i (mem_filter.1 he).1)).1
    linarith
  have hS0 : ∀ i, A i = L i →
      0 ≤ ((L i).card : ℝ) - ∑ e ∈ G.incidenceFinset i, (1 - B e) := fun i _ => by
    linarith [hspare i]
  have heff_ge : ∀ i, A i = L i → t * edgeDeg E i ≤ effSpare G β A i := fun i hi => by
    rw [hspl i hi]; linarith [hS0 i hi, hsum_ge i]
  have heff_pos : ∀ i, 2 ≤ (A i).card → 0 < effSpare G β A i := by
    intro i hi2
    have hfree : A i = L i := by
      rcases hF.lists i with h | ⟨c, _, h⟩
      · exact h
      · rw [h, card_singleton] at hi2; omega
    rw [hspl i hfree]
    have hnn : ∀ e ∈ G.incidenceFinset i, 0 ≤ β e - B e := fun e he =>
      sub_nonneg.2 (hBd e (hinc_sub i he)).1
    by_cases hex : ∃ e ∈ G.incidenceFinset i, B e < 1
    · obtain ⟨e, he, hB1⟩ := hex
      have h1 : β e - B e ≤ ∑ e ∈ G.incidenceFinset i, (β e - B e) :=
        single_le_sum hnn he
      have h2 := hmove e (hinc_sub i he) hB1
      linarith [hS0 i hfree]
    · simp only [not_exists, not_and, not_lt] at hex
      have h0 : ∑ e ∈ G.incidenceFinset i, (1 - B e) = 0 :=
        sum_eq_zero fun e he => by
          have := (hB e (hinc_sub i he)).2
          linarith [hex e he]
      rw [h0, ← hfree]
      have : (2 : ℝ) ≤ (A i).card := by exact_mod_cast hi2
      linarith [sum_nonneg hnn]
  -- masses
  set w : V → ℝ := fun i =>
    if 0 < edgeDeg E i then (edgeDeg E i : ℝ)
    else if 0 < effSpare G β A i then effSpare G β A i / t else 1 with hwdef
  have hw : ∀ i, 0 < w i := by
    intro i
    simp only [hwdef]
    split_ifs with h1 h2
    · exact_mod_cast h1
    · exact div_pos h2 ht
    · exact one_pos
  have hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i := by
    intro i
    simp only [hwdef]
    split_ifs with h1 h2
    · exact le_rfl
    · have : edgeDeg E i = 0 := by omega
      rw [this, Nat.cast_zero]; exact (div_pos h2 ht).le
    · have : edgeDeg E i = 0 := by omega
      rw [this, Nat.cast_zero]; exact zero_le_one
  have hs : ∀ i, 2 ≤ (A i).card → t * w i ≤ effSpare G β A i := by
    intro i hi2
    have hfree : A i = L i := by
      rcases hF.lists i with h | ⟨c, _, h⟩
      · exact h
      · rw [h, card_singleton] at hi2; omega
    simp only [hwdef]
    split_ifs with h1 h2
    · exact heff_ge i hfree
    · rw [mul_div_cancel₀ _ ht.ne']
    · exact absurd (heff_pos i hi2) h2
  have hEP := edge_projection G β A q hA hβ' E hEsub ht w hw hwd hs f
  -- move to the cube
  have hsub := piFinset_subset_cube hL hF.lists
  have h0 : ∀ x ∈ cube q, x ∉ Fintype.piFinset A → pw G β A x = 0 :=
    fun x _ hx => pw_eq_zero_of_not_mem G β hx
  have hπ : ∀ x ∈ cube q, 0 ≤ pw G β A x := fun x _ =>
    pw_nonneg G (fun e he => (hβpos e he).le) A x
  have hc : ∀ U, condE (Fintype.piFinset A) (pw G β A) f U = condE (cube q) (pw G β A) f U :=
    fun U => funext fun x => (condE_subset hsub h0 f U x).symm
  simp only [hc, ← wVar_subset hsub h0] at hEP
  have hZ : 0 ≤ ∑ x ∈ cube q, pw G β A x := sum_nonneg hπ
  have key := mul_le_mul_of_nonneg_left hEP hZ
  rw [mul_sum, mul_left_comm, sum_mul_wVar _ _ _ hπ] at key
  simpa only [sum_mul_wVar _ _ _ hπ] using key

end Bounds

end

end Potts.Loc
