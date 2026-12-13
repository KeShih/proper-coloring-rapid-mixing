import NoSpare.CountList
import NoSpare.BrooksRecord

/-! # Ordinary colorings with `q ≥ Δ`

The ordinary count is the list count for the uniform lists `range q`,
so the hypothesis `G.maxDegree ≤ q` gives `|A v| ≥ deg v`. The cases
`q ≤ 2` have exact formulas; a clique on `q+1` vertices forces the count
zero and is then a whole component; a large binary palette is handled by
the union bound; otherwise the Brooks repair supplies the proliferation
ratio `n (1 + n q)^3` for the general list theorem.
-/

open Finset ColoringFiveQuarters SpareOne
open scoped Classical

namespace NoSpare.Ordinary

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem count_empty [IsEmpty V] (L : V → Finset ℕ) : (Ω G L).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun v => isEmptyElim v, ?_⟩
  ext σ
  simp only [mem_singleton]
  constructor
  · intro _
    funext v
    exact isEmptyElim v
  · intro _
    rw [mem_Ω_iff]
    exact ⟨fun v => isEmptyElim v, fun u => isEmptyElim u⟩

theorem count_zero [Nonempty V] : (Ω G (unifList 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨v⟩ := ‹Nonempty V›
  have := ((mem_Ω_iff G _ σ).mp hσ).1 v
  simp [unifList] at this

theorem count_one : (Ω G (unifList 1)).card = if G.edgeFinset = ∅ then 1 else 0 := by
  have hsub : ∀ σ ∈ Ω G (unifList 1), σ = fun _ => 0 := by
    intro σ hσ
    funext v
    have := ((mem_Ω_iff G _ σ).mp hσ).1 v
    simpa [unifList] using this
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext σ
    simp only [mem_singleton]
    constructor
    · exact hsub σ
    · rintro rfl
      rw [mem_Ω_iff]
      refine ⟨fun v => by simp [unifList], fun u v huv => ?_⟩
      exfalso
      have : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      rw [h] at this
      simp at this
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have := ((mem_Ω_iff G _ σ).mp hσ).2 u v huv
      rw [hsub σ hσ] at this
      exact this rfl

/-- Two colors: zero unless bipartite, then two choices per connected component. -/
theorem count_two :
    (Ω G (unifList 2)).card =
      if G.Colorable 2 then 2 ^ Fintype.card G.ConnectedComponent else 0 := by
  split_ifs with hc
  · obtain ⟨c⟩ := hc
    have hcne : ∀ u v, G.Adj u v → (c u).val ≠ (c v).val := fun u v huv h =>
      c.valid huv (Fin.ext h)
    -- Shift the reference coloring by one bit per component.
    let Φ : (G.ConnectedComponent → Fin 2) → V → ℕ := fun f v =>
      ((c v).val + (f (G.connectedComponentMk v)).val) % 2
    have hinj : Function.Injective Φ := by
      intro f g hfg
      funext C
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        have h1 := congrFun hfg v
        simp only [Φ] at h1
        apply Fin.ext
        have := (f (G.connectedComponentMk v)).isLt
        have := (g (G.connectedComponentMk v)).isLt
        have := (c v).isLt
        omega
    have himg : Ω G (unifList 2) = univ.image Φ := by
      ext σ
      rw [mem_Ω_iff, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        have hlt : ∀ v, σ v < 2 := fun v => by simpa [unifList] using h1 v
        let d : V → Fin 2 := fun v => ⟨(σ v + (c v).val) % 2, Nat.mod_lt _ (by norm_num)⟩
        have hadj : ∀ u v, G.Adj u v → d u = d v := by
          intro u v huv
          have hne := h2 u v huv
          have := hcne u v huv
          have := hlt u
          have := hlt v
          have := (c u).isLt
          have := (c v).isLt
          apply Fin.ext
          simp only [d]
          omega
        have hwalk : ∀ u v (p : G.Walk u v), d u = d v := by
          intro u v p
          induction p with
          | nil => rfl
          | cons h _ ih => exact (hadj _ _ h).trans ih
        refine ⟨SimpleGraph.ConnectedComponent.lift d (fun u v p _ => hwalk u v p),
          mem_univ _, ?_⟩
        funext v
        simp only [Φ, SimpleGraph.ConnectedComponent.lift_mk, d]
        have := hlt v
        have := (c v).isLt
        omega
      · rintro ⟨f, -, rfl⟩
        refine ⟨fun v => by simp only [unifList, Φ, mem_range]; omega, fun u v huv => ?_⟩
        simp only [Φ]
        rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
        have := hcne u v huv
        have := (c u).isLt
        have := (c v).isLt
        have := (f (G.connectedComponentMk v)).isLt
        omega
    rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    have hp := (mem_Ω_iff G _ σ).mp hσ
    apply hc
    have hlt : ∀ v, σ v < 2 := fun v => by simpa [unifList] using hp.1 v
    exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨σ v, hlt v⟩)
      (fun {u v} huv h => hp.2 u v huv (congrArg Fin.val h))⟩

theorem count_clique {q : ℕ} (h : ¬ G.CliqueFree (q + 1)) : (Ω G (unifList q)).card = 0 := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at h
  obtain ⟨s, hs⟩ := h
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have hp := (mem_Ω_iff G _ σ).mp hσ
  have hle : s.card ≤ (range q).card := by
    refine card_le_card_of_injOn σ (fun v _ => hp.1 v) ?_
    intro a ha b hb hab
    by_contra hne
    exact hp.2 a b (hs.isClique ha hb hne) hab
  rw [hs.card_eq, card_range] at hle
  omega

/-- Under the degree bound a `(q+1)`-clique is a whole component, so it can be
detected from closed neighborhoods. -/
theorem clique_component {q : ℕ} (hΔ : G.maxDegree ≤ q) {s : Finset V}
    (hs : G.IsNClique (q + 1) s) {u : V} (hu : u ∈ s) : G.neighborFinset u = s.erase u := by
  have hsub : s.erase u ⊆ G.neighborFinset u := by
    intro v hv
    rw [mem_erase] at hv
    rw [SimpleGraph.mem_neighborFinset]
    exact hs.isClique hu hv.2 (Ne.symm hv.1)
  have hcard : (G.neighborFinset u).card ≤ (s.erase u).card := by
    rw [card_erase_of_mem hu, hs.card_eq, SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree u).trans (by omega)
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- A palette larger than `2|E|/ε` is handled by the union bound over edges. -/
theorem large_palette {q : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hq : 2 * (G.edgeFinset.card : ℝ) < ε * q) :
    |(q : ℝ) ^ Fintype.card V - (Ω G (unifList q)).card| ≤ ε * (Ω G (unifList q)).card := by
  set n := Fintype.card V
  set P : Finset (V → ℕ) := Fintype.piFinset (unifList (V := V) q) with hP
  have hΩP : Ω G (unifList q) ⊆ P := by
    unfold Ω
    exact filter_subset _ _
  have hPcard : P.card = q ^ n := by
    rw [hP, Fintype.card_piFinset]
    simp [unifList, n]
  -- Colorings monochromatic on the edge `e`.
  let S : Sym2 V → Finset (V → ℕ) := fun e =>
    P.filter (fun σ => ∀ a ∈ e, ∀ b ∈ e, σ a = σ b)
  have hcover : P \ Ω G (unifList q) ⊆ G.edgeFinset.biUnion S := by
    intro σ hσ
    rw [mem_sdiff] at hσ
    obtain ⟨hσP, hσΩ⟩ := hσ
    have hbad : ∃ u v, G.Adj u v ∧ σ u = σ v := by
      by_contra hno
      apply hσΩ
      unfold Ω
      refine mem_filter.mpr ⟨hσP, fun u v huv heq => hno ⟨u, v, huv, heq⟩⟩
    obtain ⟨u, v, huv, heq⟩ := hbad
    rw [mem_biUnion]
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, mem_filter.mpr ⟨hσP, ?_⟩⟩
    intro a ha b hb
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [heq]
  have hS : ∀ e ∈ G.edgeFinset, (S e).card * q ≤ q ^ n := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : u ≠ v := huv.ne
    rw [← hPcard, ← card_range q, ← card_product]
    refine card_le_card_of_injOn (fun x => Function.update x.1 v x.2) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_product] at hx
      have hx1 := (mem_filter.mp hx.1).1
      rw [mem_coe, hP, Fintype.mem_piFinset]
      intro w
      by_cases hw : w = v
      · subst hw
        simpa [unifList] using hx.2
      · simp only [Function.update_of_ne hw]
        exact Fintype.mem_piFinset.mp hx1 w
    · intro x hx y hy hxy
      rw [mem_coe, mem_product] at hx hy
      have hxe := (mem_filter.mp hx.1).2 u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
      have hye := (mem_filter.mp hy.1).2 u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
      have h2 : x.2 = y.2 := by
        have := congrFun hxy v
        simpa using this
      have hrest : ∀ w, w ≠ v → x.1 w = y.1 w := by
        intro w hw
        have := congrFun hxy w
        simpa [Function.update_of_ne hw] using this
      refine Prod.ext (funext fun w => ?_) h2
      by_cases hw : w = v
      · subst hw
        rw [← hxe, ← hye]
        exact hrest u hne
      · exact hrest w hw
  have hsum : (P \ Ω G (unifList q)).card ≤ ∑ e ∈ G.edgeFinset, (S e).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hsd : (P \ Ω G (unifList q)).card + (Ω G (unifList q)).card = P.card :=
    card_sdiff_add_card_eq_card hΩP
  have key : (P \ Ω G (unifList q)).card * q ≤ G.edgeFinset.card * q ^ n := by
    calc _ ≤ (∑ e ∈ G.edgeFinset, (S e).card) * q := Nat.mul_le_mul_right _ hsum
      _ = ∑ e ∈ G.edgeFinset, (S e).card * q := sum_mul _ _ _
      _ ≤ ∑ e ∈ G.edgeFinset, q ^ n := sum_le_sum hS
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hm0 : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by
    by_contra h
    push Not at h
    nlinarith
  set c := (Ω G (unifList q)).card
  set d := (P \ Ω G (unifList q)).card
  have hc : (c : ℝ) + d = (q : ℝ) ^ n := by
    have : c + d = q ^ n := by rw [add_comm, hsd, hPcard]
    exact_mod_cast this
  have hkey : (d : ℝ) * q ≤ G.edgeFinset.card * (q : ℝ) ^ n := by exact_mod_cast key
  have hN : 0 ≤ (q : ℝ) ^ n := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [show (q : ℝ) ^ n - c = d by linarith, abs_of_nonneg hd0]
  have h2 : 2 * (d : ℝ) ≤ ε * (q : ℝ) ^ n := by
    have : 2 * (d : ℝ) * q ≤ ε * (q : ℝ) ^ n * q := by nlinarith
    exact le_of_mul_le_mul_right this hq0
  have hεc : ε * (c : ℝ) = ε * (q : ℝ) ^ n - ε * d := by rw [← hc]; ring
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hε1.le)]

/-- Proliferation ratio of ordinary colorings: the number of repair records. -/
def ordK (n q : ℕ) : ℝ := n * (1 + n * q) ^ 3

theorem ord_proliferation {q : ℕ} (hq : 3 ≤ q) (hΔ : G.maxDegree ≤ q)
    (hcl : G.CliqueFree (q + 1)) :
    Proliferation G (unifList q) q (ordK (Fintype.card V) q) := by
  have h := Brooks.ord_proliferation hq (fun i => (G.degree_le_maxDegree i).trans hΔ) hcl
  rw [Brooks.code_card] at h
  unfold ordK
  push_cast at h
  exact h

omit [DecidableEq V] in
theorem one_le_ordK [Nonempty V] (q : ℕ) : 1 ≤ ordK (Fintype.card V) q := by
  unfold ordK
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) ≤ 1 + (Fintype.card V : ℝ) * q := by
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) * q := by positivity
    linarith
  have h3 : (1 : ℝ) ≤ (1 + (Fintype.card V : ℝ) * q) ^ 3 := one_le_pow₀ h1
  nlinarith

/-- Success probability of the ordinary estimator. -/
noncomputable def ordSuccess (O : EdgeOrder G) (rank : V → ℕ) (q : ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  Estimate.countSuccess O (unifList q) q rank (ordK (Fintype.card V) q) ε r

/-- The ordinary counting theorem for every `q ≥ 3` with `G.maxDegree ≤ q`. -/
theorem ordinary_count [Nonempty V] (O : EdgeOrder G) {rank : V → ℕ}
    (hr : Function.Injective rank) {q : ℕ} (hΔ : G.maxDegree ≤ q) (hq : 3 ≤ q)
    (hcl : G.CliqueFree (q + 1)) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    {r : ℕ} (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ ordSuccess O rank q ε r := by
  have hA : ∀ v, unifList (V := V) q v ⊆ range q := fun _ => subset_refl _
  have hd : ∀ v, G.degree v ≤ (unifList (V := V) q v).card := fun v => by
    simpa [unifList] using (G.degree_le_maxDegree v).trans hΔ
  unfold ordSuccess
  exact Estimate.list_count hA hd hr (ord_proliferation hq hΔ hcl) (one_le_ordK q)
    hε hε1 hδ hrδ

/-- All palettes `q ≥ Δ`: exact small cases, the clique zero, the large palette,
and the randomized estimator. -/
theorem ordinary_target [Nonempty V] (O : EdgeOrder G) {rank : V → ℕ}
    (hr : Function.Injective rank) {q : ℕ} (hΔ : G.maxDegree ≤ q)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) {r : ℕ}
    (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    (q = 0 → (Ω G (unifList q)).card = 0) ∧
    (q = 1 → (Ω G (unifList q)).card = if G.edgeFinset = ∅ then 1 else 0) ∧
    (q = 2 → (Ω G (unifList q)).card =
      if G.Colorable 2 then 2 ^ Fintype.card G.ConnectedComponent else 0) ∧
    (¬ G.CliqueFree (q + 1) → (Ω G (unifList q)).card = 0) ∧
    (2 * (G.edgeFinset.card : ℝ) < ε * q →
      |(q : ℝ) ^ Fintype.card V - (Ω G (unifList q)).card| ≤ ε * (Ω G (unifList q)).card) ∧
    (3 ≤ q → G.CliqueFree (q + 1) → 1 - δ ≤ ordSuccess O rank q ε r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, count_clique, large_palette hε hε1,
    fun hq hcl => ordinary_count O hr hΔ hq hcl hε hε1 hδ hrδ⟩
  · subst h; exact count_zero
  · subst h; exact count_one
  · subst h; exact count_two

end NoSpare.Ordinary
