import Potts.Mixing.EdgeBridge
import Potts.Model.Gap
import Potts.Prob.Poincare

/-! # Poincaré inequality and edge energy bound for the blank-free flag model

For the flag model with `lam = 0` (MIXING.md, lines 19–24):

* `poincare_avgGen`: `a · Var(g) ≤ 2 ⟨g, L g⟩` with the List Potts weight
  `pw` (unnormalized), from `averaged_gap` and `poincare_of_gap`. The kernel
  of the averaged generator consists of constants: the instance with no
  hard edges and no blanks has positive prior, and in it every site with a
  second label `c` is a singleton active tree of the pair `(x_i, c)`, so a
  function of zero energy is invariant under single-site recolorings,
  which connect `piFinset A`.
* `avgGen_energy_le`: `⟨g, L g⟩ ≤ 2 (q - 1) Σ_e E_pw[φ_e²]` for a sum
  `g = Σ_e φ_e` of edge-local functions (MIXING.md, lines 26–33), by
  averaging `energy_edge_le` over the flag prior.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace EdgeProj

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Flipping a single-site tree recolors that site. -/
theorem flip_singleton_recolor (x : V → ℕ) (i : V) (c : ℕ) :
    flip x (x i) c {{i}} = Function.update x i c := by
  funext j
  unfold flip
  by_cases hj : j = i
  · subst hj
    rw [if_pos ⟨{j}, mem_singleton_self _, mem_singleton_self _⟩, Function.update_self,
      Equiv.swap_apply_left]
  · rw [if_neg, Function.update_of_ne hj]
    rintro ⟨D, hD, hjD⟩
    rw [mem_singleton.mp hD, mem_singleton] at hjD
    exact hj hjD

/-- In the empty hard graph every site with a second label `c` is a
singleton active tree of the pair `(x_i, c)`. -/
theorem singleton_mem_trees (A : V → Finset ℕ) {x : V → ℕ} (hx : x ∈ Fintype.piFinset A)
    {i : V} {c : ℕ} (hc : c ∈ A i) : {i} ∈ trees (hard ∅) A x (x i) c := by
  rw [Endpoint.Pinning.Cube.mem_trees]
  refine ⟨subset_univ _, ?_, ?_, ?_⟩
  · have : Nonempty (↑((({i} : Finset V)) : Set V)) := ⟨⟨i, by simp⟩⟩
    have : Subsingleton (↑((({i} : Finset V)) : Set V)) := ⟨fun a b => Subtype.ext (by
      have ha := a.2
      have hb := b.2
      simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])⟩
    exact SimpleGraph.IsTree.of_subsingleton
  · intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨Or.inl rfl, Fintype.mem_piFinset.mp hx i, hc⟩
  · intro j _ k hjk
    exact absurd (hard_adj.mp hjk).1 (notMem_empty _)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (A : V → Finset ℕ)
  (q : ℕ)

/-- A sum against the averaged generator, expanded over the flag prior. -/
theorem sum_avgGen_eq (lam w : V → ℝ) (φ f : (V → ℕ) → ℝ) :
    ∑ x ∈ states A q, φ x * avgGen G β lam A q w f x =
      ∑ F ∈ flags G, prior G β lam F *
        ∑ x ∈ inst A q F, φ x * gen (hard F.1) (flagList A q F.2) w f x := by
  have h : ∀ F ∈ flags G, prior G β lam F *
      ∑ x ∈ inst A q F, φ x * gen (hard F.1) (flagList A q F.2) w f x =
        ∑ x ∈ states A q, φ x * (prior G β lam F *
          if x ∈ inst A q F then gen (hard F.1) (flagList A q F.2) w f x else 0) := by
    intro F _
    rw [mul_sum, ← sum_subset (inst_subset_states A q F)
      (f := fun x => φ x * (prior G β lam F *
        if x ∈ inst A q F then gen (hard F.1) (flagList A q F.2) w f x else 0))
      (fun x _ hx => by simp [hx])]
    exact sum_congr rfl fun x hx => by rw [if_pos hx]; ring
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [avgGen, mul_sum]

/-- Zero averaged energy (without blanks) forces a constant function on
`piFinset A`. -/
theorem kernel_const (hA : ∀ v, A v ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {f : (V → ℕ) → ℝ}
    (h0 : ∑ x ∈ Fintype.piFinset A, f x * avgGen G β 0 A q w f x = 0) :
    ∃ c, ∀ x ∈ Fintype.piFinset A, f x = c := by
  have hβ' : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1 :=
    fun e he => ⟨(hβ e he).1.le, (hβ e he).2⟩
  have hlam : ∀ v, 0 ≤ (0 : V → ℝ) v ∧ (0 : V → ℝ) v ≤ 1 := fun v => by simp
  have hd : dirichlet G β 0 A q w f = 0 := by
    rw [dirichlet, sum_states_avgGen]
    exact h0
  have hF0 : ((∅ : Finset (Sym2 V)), (∅ : Finset V)) ∈ flags G :=
    mem_product.mpr ⟨empty_mem_powerset _, mem_univ _⟩
  have hp0 : 0 < prior G β 0 ((∅ : Finset (Sym2 V)), (∅ : Finset V)) := by
    simp only [prior, notMem_empty, if_false, Pi.zero_apply, sub_zero, prod_const_one,
      mul_one]
    exact prod_pos fun e he => (hβ e he).1
  have hsingle : ∀ x ∈ Fintype.piFinset A, ∀ i, ∀ c ∈ A i,
      f (Function.update x i c) = f x := by
    intro x hx i c hc
    have hxi : x ∈ inst A q ((∅ : Finset (Sym2 V)), (∅ : Finset V)) := by
      refine mem_filter.mpr ⟨?_, fun u v huv => ?_⟩
      · show x ∈ Fintype.piFinset (flagList A q ∅)
        rw [flagList_empty]
        exact hx
      · exact absurd (hard_adj.mp huv).1 (notMem_empty _)
    have hD : {i} ∈ trees (hard (∅ : Finset (Sym2 V))) (flagList A q ∅) x (x i) c := by
      rw [flagList_empty]
      exact singleton_mem_trees A hx hc
    have := dirichlet_kernel G β 0 A q hA hβ' hlam hw hd hF0 hp0 hxi hD
    rwa [flip_singleton_recolor] at this
  have key : ∀ s : Finset V, ∀ x ∈ Fintype.piFinset A, ∀ y ∈ Fintype.piFinset A,
      (∀ i ∉ s, x i = y i) → f x = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x _ y _ h
      rw [funext fun i => h i (notMem_empty i)]
    | @insert j s hj ih =>
      intro x hx y hy h
      have hyj : y j ∈ A j := Fintype.mem_piFinset.mp hy j
      have hx' : Function.update x j (y j) ∈ Fintype.piFinset A := by
        rw [Fintype.mem_piFinset] at hx ⊢
        intro i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact hyj
        · rw [Function.update_of_ne hij]
          exact hx i
      rw [← hsingle x hx j (y j) hyj]
      apply ih _ hx' y hy
      intro i hi
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact h i (by simp [hij, hi])
  rcases (Fintype.piFinset A).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · exact ⟨0, fun x hx => absurd hx (by rw [he]; exact notMem_empty x)⟩
  · exact ⟨f x0, fun x hx => key univ x hx x0 hx0 (fun i hi => absurd (mem_univ i) hi)⟩

/-- Poincaré inequality for the List Potts weight, from the averaged gap:
`a · (Σ pw g² - (Σ pw g)² / Σ pw) ≤ 2 ⟨g, L g⟩`. -/
theorem poincare_avgGen (hA : ∀ v, A v ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {a : ℝ} (ha : 0 < a) (hs : ∀ i, 2 ≤ (A i).card → a * w i ≤ effSpare G β A i)
    (g : (V → ℕ) → ℝ) :
    a * (∑ x ∈ Fintype.piFinset A, pw G β A x * g x ^ 2 -
        (∑ x ∈ Fintype.piFinset A, pw G β A x * g x) ^ 2 /
          ∑ x ∈ Fintype.piFinset A, pw G β A x) ≤
      2 * ∑ x ∈ Fintype.piFinset A, g x * avgGen G β 0 A q w g x := by
  have hβ' : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1 :=
    fun e he => ⟨(hβ e he).1.le, (hβ e he).2⟩
  have hlam : ∀ v, 0 ≤ (0 : V → ℝ) v ∧ (0 : V → ℝ) v ≤ 1 := fun v => by simp
  have hdir : ∀ f, dirichlet G β 0 A q w f =
      ∑ x ∈ Fintype.piFinset A, f x * avgGen G β 0 A q w f x :=
    fun f => sum_states_avgGen G β A q w f f
  refine poincare_of_gap (Fintype.piFinset A) (pw G β A)
    (fun x hx => pw_pos G β A (fun e he => (hβ e he).1) hx) (avgGen G β 0 A q w)
    (fun f g x => avgGen_add G β 0 A q w f g x) (fun c f x => avgGen_smul G β 0 A q w c f x)
    (fun f g hfg x _ => avgGen_congr G β A q w hfg x) ?_ ?_ ?_ ha ?_ g
  · intro f g
    have := dirichlet_symm G β 0 A q hA w f g
    rwa [sum_states_avgGen, sum_states_avgGen] at this
  · intro f
    rw [← hdir]
    exact dirichlet_nonneg G β 0 A q hA hβ' hlam hw f
  · intro f hf
    exact kernel_const G β A q hA hβ hw hf
  · intro f
    have hs' : ∀ i, Movable A 0 i → a * w i ≤ effSpare G β A i + (0 : V → ℝ) i := by
      intro i hi
      simp only [Movable, Pi.zero_apply, if_true, add_zero] at hi
      simpa using hs i hi
    have := averaged_gap G β 0 A q hA hβ' hlam hw ha.le hs' f
    rwa [hdir, genNormSq_zero_eq G β A q w hA] at this

/-- `⟨g, L g⟩ ≤ 2 (q - 1) Σ_e Σ pw φ_e²` for a sum of edge-local functions. -/
theorem avgGen_energy_le (hA : ∀ v, A v ⊆ range q) (hq : 1 ≤ q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (E : Finset (Sym2 V)) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i) (φ : Sym2 V → (V → ℕ) → ℝ)
    (hφ : ∀ e ∈ E, LocalTo (ends e) (φ e)) :
    ∑ x ∈ Fintype.piFinset A, (∑ e ∈ E, φ e x) *
        avgGen G β 0 A q w (fun y => ∑ e ∈ E, φ e y) x ≤
      2 * ((q : ℝ) - 1) * ∑ e ∈ E, ∑ x ∈ Fintype.piFinset A, pw G β A x * φ e x ^ 2 := by
  have hlam : ∀ v, 0 ≤ (0 : V → ℝ) v ∧ (0 : V → ℝ) v ≤ 1 := fun v => by simp
  rw [← sum_states_avgGen G β A q w, sum_avgGen_eq G β A q 0 w]
  have h2 : ∀ F ∈ flags G, prior G β 0 F * ∑ x ∈ inst A q F, (∑ e ∈ E, φ e x) *
        gen (hard F.1) (flagList A q F.2) w (fun y => ∑ e ∈ E, φ e y) x ≤
      ∑ e ∈ E, 2 * ((q : ℝ) - 1) * (prior G β 0 F * ∑ x ∈ inst A q F, φ e x ^ 2) := by
    intro F _
    by_cases hF : F.2 = ∅
    · have hL : ∀ v, flagList A q F.2 v ⊆ range q := by
        rw [hF, flagList_empty]
        exact hA
      have := energy_edge_le (H := hard F.1) (L := flagList A q F.2) hq hL E hw hwd φ hφ
      calc _ ≤ prior G β 0 F *
            (2 * ((q : ℝ) - 1) * ∑ e ∈ E, ∑ x ∈ inst A q F, φ e x ^ 2) :=
            mul_le_mul_of_nonneg_left this (prior_nonneg G β 0 hβ hlam F)
        _ = _ := by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun e _ => by ring
    · rw [prior_zero_of_ne G β hF]
      simp
  calc _ ≤ ∑ F ∈ flags G, ∑ e ∈ E,
        2 * ((q : ℝ) - 1) * (prior G β 0 F * ∑ x ∈ inst A q F, φ e x ^ 2) := sum_le_sum h2
    _ = ∑ e ∈ E, 2 * ((q : ℝ) - 1) *
          ∑ F ∈ flags G, prior G β 0 F * ∑ x ∈ inst A q F, φ e x ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by rw [mul_sum]
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by rw [sum_prior_inst G β A q hA (fun x => φ e x ^ 2)]

end

end EdgeProj

end Potts
