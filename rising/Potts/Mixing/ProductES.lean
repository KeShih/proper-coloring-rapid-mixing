import Potts.Mixing.Family

/-! # Efron–Stein at the end of the localization

When every free edge has factor `1`, a pinned Potts weight is a product over
its free sites: every remaining interaction couples a free site to a pin.
This is expressed by the *swap identity* at a free site `v`:
`π x · π y = π (x with x_v := y_v) · π (y with y_v := x_v)`.
It makes the label at `v` independent of the other labels, so for a
function `m` of the other labels `E[m | X_v]` is constant and
`Var(E[f | X_v]) ≤ E Var(f | X_{-v})`. Pinning the free sites one at a time
(law of total variance plus superadditivity) gives the Efron–Stein bound
`Var f ≤ Σ_i E Var(f | X_{-i})` (unnormalized).
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Laws at the end of the localization: free edges have factor one. -/
structure Saturated (G : SimpleGraph V) [DecidableRel G.Adj] (L A : V → Finset ℕ)
    (β : Sym2 V → ℝ) : Prop where
  lists : PinLists L A
  free : ∀ e ∈ freeEdges G L A, β e = 1
  pos : ∀ e ∈ G.edgeFinset, 0 < β e

section Swap

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L A : V → Finset ℕ} {β : Sym2 V → ℝ}

private theorem es_update_mem {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) {v : V}
    {c : ℕ} (hc : c ∈ A v) : Function.update x v c ∈ Fintype.piFinset A := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  by_cases hi : i = v
  · subst i; simpa using hc
  · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hx i

theorem pw_swap (hS : Saturated G L A β) {v : V} (hv : A v = L v) (x y : V → ℕ) :
    pw G β A x * pw G β A y =
      pw G β A (Function.update x v (y v)) * pw G β A (Function.update y v (x v)) := by
  have hmem : x ∈ Fintype.piFinset A ∧ y ∈ Fintype.piFinset A ↔
      Function.update x v (y v) ∈ Fintype.piFinset A ∧
      Function.update y v (x v) ∈ Fintype.piFinset A := by
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨es_update_mem hx (Fintype.mem_piFinset.1 hy v),
        es_update_mem hy (Fintype.mem_piFinset.1 hx v)⟩
    · rintro ⟨hx, hy⟩
      constructor
      · have h : x v ∈ A v := by simpa using Fintype.mem_piFinset.1 hy v
        simpa using es_update_mem hx h
      · have h : y v ∈ A v := by simpa using Fintype.mem_piFinset.1 hx v
        simpa using es_update_mem hy h
  by_cases h : x ∈ Fintype.piFinset A ∧ y ∈ Fintype.piFinset A
  · obtain ⟨hx', hy'⟩ := hmem.mp h
    obtain ⟨hx, hy⟩ := h
    have hpin (u : V) (hu : A u ≠ L u) : x u = y u := by
      obtain ⟨c, _, hc⟩ := (hS.lists u).resolve_left hu
      have h1 := Fintype.mem_piFinset.1 hx u
      have h2 := Fintype.mem_piFinset.1 hy u
      rw [hc, mem_singleton] at h1 h2
      exact h1.trans h2.symm
    have hfree (i j : V) (he : s(i,j) ∈ G.edgeFinset)
        (hi : A i = L i) (hj : A j = L j) : β s(i,j) = 1 := by
      apply hS.free
      refine mem_filter.mpr ⟨he, fun w hw => ?_⟩
      rw [mem_ends, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hi
      · exact hj
    simp only [pw, if_pos hx, if_pos hy, if_pos hx', if_pos hy', one_mul, mono, prod_filter]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | h i j =>
      simp only [Sym2.lift_mk, decide_eq_true_eq]
      by_cases hi : i = v
      · subst i
        by_cases hj : j = v
        · subst j; simp
        rw [Function.update_self, Function.update_self, Function.update_of_ne hj,
          Function.update_of_ne hj]
        by_cases hf : A j = L j
        · simp [hfree v j he hv hf]
        rw [hpin j hf, mul_comm]
      by_cases hj : j = v
      · subst j
        rw [Function.update_self, Function.update_self, Function.update_of_ne hi,
          Function.update_of_ne hi]
        by_cases hf : A i = L i
        · simp [hfree i v he hf hv]
        rw [hpin i hf, mul_comm]
      simp only [Function.update_of_ne hi, Function.update_of_ne hj]
  · have h' := mt hmem.mpr h
    rcases not_and_or.mp h with hn | hn <;> rcases not_and_or.mp h' with hm | hm <;>
      simp [pw, hn, hm]

theorem condE_site_const {q : ℕ} (hL : ∀ v, L v ⊆ range q) (hLne : ∀ v, (L v).Nonempty)
    (hS : Saturated G L A β) {v : V} (hv : A v = L v) {m : (V → ℕ) → ℝ}
    (hm : ∀ x c, m (Function.update x v c) = m x) {x y : V → ℕ}
    (hx : x ∈ Fintype.piFinset A) (hy : y ∈ Fintype.piFinset A) :
    condE (cube q) (pw G β A) m {v} x = condE (cube q) (pw G β A) m {v} y := by
  have hsub := piFinset_subset_cube hL hS.lists
  have h0 : ∀ z ∈ cube q, z ∉ Fintype.piFinset A → pw G β A z = 0 :=
    fun z _ hz => pw_eq_zero_of_not_mem G β hz
  rw [condE_subset hsub h0, condE_subset hsub h0]
  let B (w : V → ℕ) := (Fintype.piFinset A).filter (fun z => z v = w v)
  let π := pw G β A
  have hxv := Fintype.mem_piFinset.1 hx v
  have hmap {w z : V → ℕ} (hw : w ∈ Fintype.piFinset A)
      (hz : z ∈ Fintype.piFinset A) : Function.update z v (w v) ∈ B w :=
    mem_filter.mpr ⟨es_update_mem hz (Fintype.mem_piFinset.1 hw v), Function.update_self ..⟩
  have hscale (g : (V → ℕ) → ℝ) (hg : ∀ z c, g (Function.update z v c) = g z) :
      π y * (∑ z ∈ B x, π z * g z) =
      π (Function.update y v (x v)) * (∑ z ∈ B y, π z * g z) := by
    rw [mul_sum, mul_sum]
    refine sum_bij' (fun z _ => Function.update z v (y v))
      (fun z _ => Function.update z v (x v))
      (fun z hz => hmap hy (mem_filter.mp hz).1)
      (fun z hz => hmap hx (mem_filter.mp hz).1) ?_ ?_ ?_
    · intro z hz
      have hzx := (mem_filter.mp hz).2
      simp only [Function.update_idem, ← hzx, Function.update_eq_self]
    · intro z hz
      have hzy := (mem_filter.mp hz).2
      simp only [Function.update_idem, ← hzy, Function.update_eq_self]
    · intro z hz
      have he := pw_swap hS hv z y
      rw [(mem_filter.mp hz).2] at he
      rw [hg, ← mul_assoc, ← mul_assoc, mul_comm (π y), mul_comm (π (Function.update y v (x v)))]
      exact congrArg (fun t => t * g z) he
  have hn := hscale m hm
  have hd := hscale (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at hd
  have hp : π y ≠ 0 := (pw_pos G hS.pos hy).ne'
  have hp' : π (Function.update y v (x v)) ≠ 0 :=
    (pw_pos G hS.pos (es_update_mem hy hxv)).ne'
  simp only [condE, mem_singleton, forall_eq]
  change (∑ z ∈ B x, π z * m z) / (∑ z ∈ B x, π z) =
    (∑ z ∈ B y, π z * m z) / (∑ z ∈ B y, π z)
  rw [← mul_div_mul_left _ _ hp, hn, hd, mul_div_mul_left _ _ hp']

theorem cvar_condE_site_le {q : ℕ} (hL : ∀ v, L v ⊆ range q) (hLne : ∀ v, (L v).Nonempty)
    (hS : Saturated G L A β) {v : V} (hv : A v = L v) (f : (V → ℕ) → ℝ) :
    cvar (cube q) (pw G β A) (condE (cube q) (pw G β A) f {v}) ∅ ≤
      cvar (cube q) (pw G β A) f (univ.erase v) := by
  let X := Fintype.piFinset A
  let π := pw G β A
  let U := univ.erase v
  let m := condE X π f U
  have hsub := piFinset_subset_cube hL hS.lists
  have h0 : ∀ z ∈ cube q, z ∉ X → π z = 0 :=
    fun z _ hz => pw_eq_zero_of_not_mem G β hz
  have hπ : ∀ x ∈ X, 0 ≤ π x := fun x hx => (pw_pos G hS.pos hx).le
  have hm : ∀ x c, m (Function.update x v c) = m x := by
    intro x c
    exact condE_congr X π f U fun i hi => Function.update_of_ne (mem_erase.mp hi).1 ..
  have hc : UConst X ∅ (condE X π m {v}) := by
    intro x hx y hy _
    rw [← condE_subset hsub h0, ← condE_subset hsub h0]
    exact condE_site_const hL hLne hS hv hm hx hy
  have hcf : condE (cube q) π f {v} = condE X π f {v} :=
    funext (condE_subset hsub h0 f {v})
  rw [cvar_subset hsub h0, cvar_subset hsub h0, hcf]
  apply (cvar_le_of_uconst _ hπ hc).trans
  have hd : ∀ x, condE X π f {v} x - condE X π m {v} x =
      condE X π (fun z => f z - m z) {v} x := by
    intro x
    simp only [condE, mul_sub, sum_sub_distrib, sub_div]
  simp only [hd]
  exact sum_sq_condE_le (fun z => f z - m z) hπ

end Swap

section Pinning

/-- Pinning a label already in the list restricts the weight to its fiber. -/
private theorem es_pin_weight {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ}
    {β : Sym2 V → ℝ} {v : V} {c : ℕ} (hc : c ∈ A v) (x : V → ℕ) :
    pw G β (Function.update A v {c}) x = if x v = c then pw G β A x else 0 := by
  have hmem : x ∈ Fintype.piFinset (Function.update A v {c}) ↔
      x v = c ∧ x ∈ Fintype.piFinset A := by
    constructor
    · intro hx
      have hxv : x v = c := by simpa using Fintype.mem_piFinset.1 hx v
      refine ⟨hxv, Fintype.mem_piFinset.2 fun i => ?_⟩
      by_cases hi : i = v
      · rwa [hi, hxv]
      · simpa only [Function.update_of_ne hi] using Fintype.mem_piFinset.1 hx i
    · rintro ⟨hxv, hx⟩
      refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hi : i = v
      · simp [hi, hxv]
      · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hx i
  by_cases h : x v = c <;> simp [pw, hmem, h]

/-- Conditioning on a site is exactly the sum of unnormalized variances
over its nonempty fibers. -/
private theorem es_fiber_variance (Ω : Finset (V → ℕ)) (π f : (V → ℕ) → ℝ)
    (v : V) (K : Finset ℕ) (hπ : ∀ x ∈ Ω, x v ∉ K → π x = 0) :
    (∑ c ∈ K, cvar Ω (fun x => if x v = c then π x else 0) f ∅) =
      cvar Ω π f {v} := by
  have he (x : V → ℕ) : condE Ω π f {v} x =
      wE Ω (fun y => if y v = x v then π y else 0) f := by
    simp only [condE, mem_singleton, forall_eq, wE, sum_filter, ite_mul, zero_mul]
  unfold cvar
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp only [condE_empty]
  by_cases h : x v ∈ K
  · rw [sum_eq_single_of_mem (x v) h, if_pos rfl, he]
    intro c _ hc
    rw [if_neg (Ne.symm hc), zero_mul]
  · rw [hπ x hx h, zero_mul]
    exact sum_eq_zero fun c hc => by simp [hπ x hx h]

end Pinning

theorem product_efron_stein {G : SimpleGraph V} [DecidableRel G.Adj] {L A : V → Finset ℕ}
    {β : Sym2 V → ℝ} {q : ℕ} (hL : ∀ v, L v ⊆ range q) (hLne : ∀ v, (L v).Nonempty)
    (hS : Saturated G L A β) (f : (V → ℕ) → ℝ) :
    cvar (cube q) (pw G β A) f ∅ ≤ ∑ i, cvar (cube q) (pw G β A) f (univ.erase i) := by
  let Ω := cube (V := V) q
  have hnn (A' : V → Finset ℕ) : ∀ x ∈ Ω, 0 ≤ pw G β A' x :=
    fun x _ => pw_nonneg G (fun e he => (hS.pos e he).le) A' x
  have aux (S : Finset V) : ∀ A' : V → Finset ℕ, Saturated G L A' β →
      (∀ i, i ∉ S → ∃ c, A' i = {c}) →
      cvar Ω (pw G β A') f ∅ ≤ ∑ i ∈ S, cvar Ω (pw G β A') f (univ.erase i) := by
    induction S using Finset.induction_on with
    | empty =>
      intro B _ hfixed
      choose x₀ hx₀ using fun i => hfixed i (notMem_empty _)
      have h0 : ∀ x ∈ Ω, x ≠ x₀ → pw G β B x = 0 := by
        intro x _ hne
        apply pw_eq_zero_of_not_mem
        intro hx
        apply hne
        funext i
        simpa only [hx₀ i, mem_singleton] using Fintype.mem_piFinset.1 hx i
      rw [cvar_eq_zero_of_single h0, sum_empty]
    | @insert v S hvS ih =>
      intro B hB hfixed
      rw [sum_insert hvS]
      by_cases hv : B v = L v
      · let π := pw G β B
        let πc := fun c : ℕ => fun x : V → ℕ => if x v = c then π x else 0
        have hsupport : ∀ x ∈ Ω, x v ∉ B v → π x = 0 := by
          intro x _ hx
          exact pw_eq_zero_of_not_mem G β (fun h => hx (Fintype.mem_piFinset.1 h v))
        have hπc : ∀ c ∈ B v, ∀ x ∈ Ω, 0 ≤ πc c x := by
          intro c _ x hx
          dsimp [πc, π]
          split
          · exact hnn B x hx
          · exact le_rfl
        have hsum : ∀ x ∈ Ω, π x = ∑ c ∈ B v, πc c x := by
          intro x hx
          by_cases h : x v ∈ B v
          · simp [πc, h]
          · simp [πc, hsupport x hx h]
        have hind : ∀ c ∈ B v, cvar Ω (πc c) f ∅ ≤
            ∑ i ∈ S, cvar Ω (πc c) f (univ.erase i) := by
          intro c hc
          let C := Function.update B v {c}
          have hC : Saturated G L C β := by
            refine ⟨?_, ?_, hB.pos⟩
            · intro i
              by_cases hi : i = v
              · subst i
                exact Or.inr ⟨c, hv ▸ hc, Function.update_self ..⟩
              · simpa only [C, Function.update_of_ne hi] using hB.lists i
            · intro e he
              obtain ⟨heG, hends⟩ := mem_filter.mp he
              apply hB.free
              refine mem_filter.mpr ⟨heG, fun i hi => ?_⟩
              by_cases hiv : i = v
              · exact hiv ▸ hv
              · simpa only [C, Function.update_of_ne hiv] using hends i hi
          have hcfix : ∀ i, i ∉ S → ∃ a, C i = {a} := by
            intro i hi
            by_cases hiv : i = v
            · subst i; exact ⟨c, Function.update_self ..⟩
            · simpa only [C, Function.update_of_ne hiv] using
                hfixed i (by simp [hiv, hi])
          have heq : pw G β C = πc c := funext (es_pin_weight hc)
          rw [← heq]
          exact ih C hC hcfix
        have hrem : cvar Ω π f {v} ≤ ∑ i ∈ S, cvar Ω π f (univ.erase i) := by
          rw [← es_fiber_variance Ω π f v (B v) hsupport]
          apply (sum_le_sum hind).trans
          rw [sum_comm]
          exact sum_le_sum fun i _ => sum_cvar_le f (B v) πc hπc hsum
        rw [cvar_empty_eq f (U := {v}) (hnn B)]
        rw [add_comm]
        exact add_le_add (cvar_condE_site_le hL hLne hB hv f) hrem
      · have hfix : ∀ i, i ∉ S → ∃ c, B i = {c} := by
          intro i hi
          by_cases hiv : i = v
          · subst i
            obtain ⟨c, _, hc⟩ := (hB.lists v).resolve_left hv
            exact ⟨c, hc⟩
          exact hfixed i (by simp [hiv, hi])
        exact (ih B hB hfix).trans (le_add_of_nonneg_left
          (cvar_nonneg Ω _ f (univ.erase v) (hnn B)))
  exact aux univ A hS (fun i hi => (hi (mem_univ i)).elim)


end

end Potts.Loc

