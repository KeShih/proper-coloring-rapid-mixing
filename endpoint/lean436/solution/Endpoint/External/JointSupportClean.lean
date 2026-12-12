import Endpoint.External.JointSupportSweep

/-! # Clean rows and `support:sweep`

The paper draws a uniform variable `U_s` for each singleton in advance and
places the event "the redraw gives a colour of the pair" in the initial
interval of length `π_s ≤ p_s = 2/(a_s q)`; `s` is *marked* if `U_s ≤ p_s`.
We realise this coupling as a kernel on pairs (colouring, set of marks):
at a surviving redraw at `s` with pair probability `π = pairProb`, a colour of
the pair is drawn with its heat-bath weight and `s` is marked; a colour `c`
outside the pair is drawn with its heat-bath weight, and `s` is marked with
conditional probability `(p_s - π)/(1 - π)`. Hence

* forgetting the marks gives the killed sweep (`markedSweep_marginal`);
* the law of the marks is dominated by the product of Bernoulli(`p_s`)
  laws, pointwise, also on killed paths (`markedSweep_marks`);
* every singleton finally coloured in the pair is marked
  (`markedSweep_users`).

A row of `Y_i` is clean for a set of marks `M` if none of its singleton
neighbours is marked. `clean_tail` is the product-measure estimate
`P(clean < 4βq) ≤ 1 - 4β` (from `eq:broad`, `∏ (1 - p_s) ≥ e^{-2ℓ_y}` and
the reverse Markov inequality), and `sweep_broad` is `support:sweep`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- The heat-bath probability `π_s` of a colour of the pair at `s`. -/
def pairProb (a b : ℕ) (x : W → ℕ) (s : W) : ℝ :=
  (((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card : ℝ) / palette G q x s

/-- One marked redraw at `s` with floor `θ` and marking probability `2/θ`. -/
def markedStep (a b : ℕ) (θ : ℝ) (s : W) :
    St G q × Finset W → St G q × Finset W → ℝ := fun p p' =>
  if θ ≤ (palette G q p.1.1 s : ℝ) then
    heat G q s p.1 p'.1 *
      (if p'.1.1 s = a ∨ p'.1.1 s = b then (if p'.2 = insert s p.2 then 1 else 0)
       else if p'.2 = insert s p.2 then
          (2 / θ - pairProb G q a b p.1.1 s) / (1 - pairProb G q a b p.1.1 s)
       else if p'.2 = p.2 then (1 - 2 / θ) / (1 - pairProb G q a b p.1.1 s) else 0)
  else 0

/-- The marked sweep over the sites of `l`. -/
def markedSweep (a b : ℕ) (θ : W → ℝ) (l : List W) :
    St G q × Finset W → St G q × Finset W → ℝ :=
  chain (l.map fun s => markedStep G q a b (θ s) s)

variable {G q}

/-- Rows of `Y_i` with no marked singleton neighbour. -/
def clean (D : Data G q) (i : Fin D.F.N) (M : Finset W) : ℕ :=
  ((D.F.Y i).filter fun y => Disjoint (G.neighborFinset y ∩ D.F.S) M).card

omit [DecidableEq W] in
private theorem pairProb_nonneg' (a b : ℕ) (x : W → ℕ) (s : W) : 0 ≤ pairProb G q a b x s := by
  unfold pairProb; positivity

omit [DecidableEq W] in
private theorem pairProb_le' (a b : ℕ) {θ : ℝ} (hθ : 0 < θ) {x : W → ℕ} {s : W}
    (h : θ ≤ (palette G q x s : ℝ)) : pairProb G q a b x s ≤ 2 / θ := by
  unfold pairProb
  have hcard : ((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card ≤ 2 := by
    calc _ ≤ ({a, b} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro c hc
          rw [Finset.mem_filter] at hc
          rcases hc.2 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hP : 0 < (palette G q x s : ℝ) := lt_of_lt_of_le hθ h
  rw [div_le_div_iff₀ hP hθ]
  have : (((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  nlinarith

private theorem two_div_le_half {θ : ℝ} (hθ : 4 ≤ θ) : 2 / θ ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private theorem markedStep_nonneg' (a b : ℕ) {θ : ℝ} (hθ : 4 ≤ θ) (s : W)
    (p p' : St G q × Finset W) : 0 ≤ markedStep G q a b θ s p p' := by
  unfold markedStep
  by_cases h1 : θ ≤ (palette G q p.1.1 s : ℝ)
  · rw [if_pos h1]
    have hπ := pairProb_le' (G := G) (q := q) a b (by linarith) h1
    have hπ0 := pairProb_nonneg' (G := G) (q := q) a b p.1.1 s
    have h2 := two_div_le_half hθ
    have h3 : 0 < 2 / θ := by apply div_pos <;> linarith
    apply mul_nonneg (heat_nonneg _ _ _)
    split_ifs <;> first | positivity | (apply div_nonneg <;> linarith)
  · rw [if_neg h1]

private theorem markedSweep_cons' (a b : ℕ) (θ : W → ℝ) (s : W) (l : List W)
    (p r : St G q × Finset W) :
    markedSweep G q a b θ (s :: l) p r =
      ∑ p', markedStep G q a b (θ s) s p p' * markedSweep G q a b θ l p' r := rfl

private theorem sweep_cons' (θ : W → ℝ) (s : W) (l : List W) (x y : St G q) :
    sweep G q θ (s :: l) x y = ∑ z, killedHeat G q (θ s) s x z * sweep G q θ l z y := rfl

theorem markedSweep_nonneg (a b : ℕ) (θ : W → ℝ) (l : List W) (hθ : ∀ s ∈ l, 4 ≤ θ s)
    (p p' : St G q × Finset W) : 0 ≤ markedSweep G q a b θ l p p' := by
  induction l generalizing p with
  | nil =>
    simp only [markedSweep, List.map_nil, chain, kid]
    split_ifs <;> norm_num
  | cons s l ih =>
    rw [markedSweep_cons']
    apply Finset.sum_nonneg
    intro p'' _
    exact mul_nonneg (markedStep_nonneg' a b (hθ s List.mem_cons_self) s p p'')
      (ih (fun t ht => hθ t (List.mem_cons_of_mem s ht)) p'')

private theorem markedStep_ne_zero' {a b : ℕ} {θ : ℝ} {s : W} {x z : St G q} {M N : Finset W}
    (h : markedStep G q a b θ s (x, M) (z, N) ≠ 0) :
    θ ≤ (palette G q x.1 s : ℝ) ∧ (∀ v, v ≠ s → z.1 v = x.1 v) ∧ (N = insert s M ∨ N = M) ∧
      ((z.1 s = a ∨ z.1 s = b) → N = insert s M) := by
  unfold markedStep heat at h
  dsimp only at h
  by_cases h1 : θ ≤ (palette G q x.1 s : ℝ)
  · rw [if_pos h1] at h
    by_cases h2 : ∀ v, v ≠ s → z.1 v = x.1 v
    · rw [if_pos h2] at h
      refine ⟨h1, h2, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        apply h
        split_ifs <;> simp_all
      · intro hz
        by_contra hc
        apply h
        rw [if_pos hz, if_neg hc, mul_zero]
    · rw [if_neg h2, zero_mul] at h
      exact absurd rfl h
  · rw [if_neg h1] at h
    exact absurd rfl h

private theorem markedSweep_support (a b : ℕ) (θ : W → ℝ) (l : List W) (hl : l.Nodup)
    {x y : St G q} {M M' : Finset W} (h : markedSweep G q a b θ l (x, M) (y, M') ≠ 0) :
    M ⊆ M' ∧ M' ⊆ M ∪ l.toFinset ∧ (∀ t ∈ l, (y.1 t = a ∨ y.1 t = b) → t ∈ M') ∧
      (∀ v, v ∉ l → y.1 v = x.1 v) := by
  induction l generalizing x M with
  | nil =>
    simp only [markedSweep, List.map_nil, chain, kid] at h
    split_ifs at h with hxy
    · simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simp
    · exact absurd rfl h
  | cons s l ih =>
    rw [markedSweep_cons'] at h
    obtain ⟨⟨z, N⟩, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := markedStep_ne_zero' (left_ne_zero_of_mul hz)
    have h2 := right_ne_zero_of_mul hz
    rw [List.nodup_cons] at hl
    obtain ⟨i1, i2, i3, i4⟩ := ih hl.2 h2
    obtain ⟨_, hzx, hN, hNp⟩ := h1
    have hMN : M ⊆ N := by
      rcases hN with rfl | rfl
      · exact Finset.subset_insert _ _
      · exact le_refl _
    refine ⟨hMN.trans i1, ?_, ?_, ?_⟩
    · intro t ht
      have := i2 ht
      rw [Finset.mem_union] at this ⊢
      rw [List.toFinset_cons, Finset.mem_insert]
      rw [List.mem_toFinset] at this ⊢
      rcases this with h | h
      · rcases hN with rfl | rfl
        · rw [Finset.mem_insert] at h; tauto
        · tauto
      · tauto
    · intro t ht hy
      rcases List.mem_cons.mp ht with rfl | ht'
      · have hys : y.1 t = z.1 t := i4 t hl.1
        rw [hys] at hy
        exact i1 (by rw [hNp hy]; exact Finset.mem_insert_self _ _)
      · exact i3 t ht' hy
    · intro v hv
      rw [List.mem_cons, not_or] at hv
      rw [i4 v hv.2, hzx v hv.1]

private theorem markedStep_sum_marks (a b : ℕ) {θ : ℝ} (hθ : 4 ≤ θ) (s : W) (x z : St G q)
    {M : Finset W} (hM : s ∉ M) :
    ∑ N : Finset W, markedStep G q a b θ s (x, M) (z, N) = killedHeat G q θ s x z := by
  unfold markedStep killedHeat
  dsimp only
  by_cases h1 : θ ≤ (palette G q x.1 s : ℝ)
  · simp only [if_pos h1]
    rw [← Finset.mul_sum]
    have hne : insert s M ≠ M := fun h => hM (h ▸ Finset.mem_insert_self s M)
    have hπ := pairProb_le' (G := G) (q := q) a b (by linarith) h1
    have h2 := two_div_le_half hθ
    have hπ1 : 1 - pairProb G q a b x.1 s ≠ 0 := by linarith
    by_cases hz : z.1 s = a ∨ z.1 s = b
    · simp only [if_pos hz]
      rw [Finset.sum_ite_eq']
      simp
    · simp only [if_neg hz]
      rw [Fintype.sum_eq_add (insert s M) M hne]
      · simp only [if_neg hne.symm, ↓reduceIte]
        have e : (2 / θ - pairProb G q a b x.1 s) / (1 - pairProb G q a b x.1 s) +
            (1 - 2 / θ) / (1 - pairProb G q a b x.1 s) = 1 := by
          rw [← add_div, div_eq_one_iff_eq hπ1]; ring
        rw [e, mul_one]
      · intro N hN
        simp [hN.1, hN.2]
  · simp [if_neg h1]

/-- Forgetting the marks gives the killed sweep. -/
theorem markedSweep_marginal (a b : ℕ) (θ : W → ℝ) (l : List W) (hl : l.Nodup)
    (hθ : ∀ s ∈ l, 4 ≤ θ s) (x y : St G q) (M : Finset W) (hM : ∀ s ∈ l, s ∉ M) :
    ∑ M' : Finset W, markedSweep G q a b θ l (x, M) (y, M') = sweep G q θ l x y := by
  induction l generalizing x M with
  | nil =>
    simp only [markedSweep, sweep, List.map_nil, chain, kid, Prod.mk.injEq]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have hsl := hl.1
    have hθ' : ∀ t ∈ l, 4 ≤ θ t := fun t ht => hθ t (List.mem_cons_of_mem s ht)
    simp_rw [markedSweep_cons']
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have key : ∀ p : St G q × Finset W,
        markedStep G q a b (θ s) s (x, M) p * ∑ M', markedSweep G q a b θ l p (y, M') =
          markedStep G q a b (θ s) s (x, M) p * sweep G q θ l p.1 y := by
      rintro ⟨z, N⟩
      by_cases h0 : markedStep G q a b (θ s) s (x, M) (z, N) = 0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨_, _, hN, _⟩ := markedStep_ne_zero' h0
        rw [ih hl.2 hθ' z N ?_]
        intro t ht
        have htM := hM t (List.mem_cons_of_mem s ht)
        rcases hN with rfl | rfl
        · rw [Finset.mem_insert]
          rintro (rfl | h)
          · exact hsl ht
          · exact htM h
        · exact htM
    rw [Finset.sum_congr rfl fun p _ => key p, Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.sum_mul]
    rw [sweep_cons']
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [markedStep_sum_marks a b (hθ s List.mem_cons_self) s x z (hM s List.mem_cons_self)]

omit [DecidableEq W] in
private theorem avail_congr_off' {s : W} {x y : W → ℕ} (h : ∀ v, v ≠ s → y v = x v) :
    avail G (unifList q) y s = avail G (unifList q) x s := by
  unfold avail
  refine Finset.filter_congr fun c _ => ?_
  constructor <;> intro hc u hu
  · rw [← h u (G.ne_of_adj hu).symm]; exact hc u hu
  · rw [h u (G.ne_of_adj hu).symm]; exact hc u hu

private theorem heat_sum_fun (s : W) (x : St G q) (g : ℕ → ℝ) :
    ∑ z, heat G q s x z * g (z.1 s) =
      (∑ c ∈ avail G (unifList q) x.1 s, g c) / palette G q x.1 s := by
  unfold heat
  have e : ∀ z : St G q, (if ∀ v, v ≠ s → z.1 v = x.1 v then 1 / (palette G q x.1 s : ℝ)
      else 0) * g (z.1 s) =
      if ∀ v, v ≠ s → z.1 v = x.1 v then g (z.1 s) / palette G q x.1 s else 0 := by
    intro z; split_ifs <;> ring
  simp_rw [e]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  congr 1
  symm
  refine Finset.sum_bij (fun c hc => (⟨recolor x.1 s c, recolor_mem_Ω x.2 hc⟩ : St G q))
    ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    simp [recolor, Function.update, hv]
  · intro c1 h1 c2 h2 heq
    have := congrArg (fun y : St G q => y.1 s) heq
    simpa [recolor] using this
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y.1 s, ?_, ?_⟩
    · rw [← avail_congr_off' hy.2]
      exact self_mem_avail y.2 s
    · apply Subtype.ext
      funext v
      by_cases hv : v = s
      · subst hv; simp [recolor]
      · simp [recolor, Function.update, hv, hy.2 v hv]
  · intro c hc
    simp [recolor]

omit [DecidableEq W] in
/-- The decomposition of the palette into pair and non-pair colours. -/
private theorem pair_split (a b : ℕ) (x : W → ℕ) (s : W) (u v : ℝ) :
    (∑ c ∈ avail G (unifList q) x s, if c = a ∨ c = b then u else v) =
      ((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card * u +
        ((palette G q x s : ℝ) -
          ((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card) * v := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := Finset.card_filter_add_card_filter_not (fun c => c = a ∨ c = b)
    (s := avail G (unifList q) x s)
  have h' : (((avail G (unifList q) x s).filter fun c => ¬(c = a ∨ c = b)).card : ℝ) =
      (palette G q x s : ℝ) - ((avail G (unifList q) x s).filter fun c => c = a ∨ c = b).card := by
    unfold palette availCard
    rw [← h]; push_cast; ring
  rw [h']

private theorem markedStep_sum_insert (a b : ℕ) {θ : ℝ} (hθ : 4 ≤ θ) (s : W) (x : St G q)
    (M : Finset W) : ∑ z, markedStep G q a b θ s (x, M) (z, insert s M) ≤ 2 / θ := by
  unfold markedStep
  dsimp only
  by_cases h1 : θ ≤ (palette G q x.1 s : ℝ)
  · simp only [if_pos h1, ↓reduceIte]
    have hπ := pairProb_le' (G := G) (q := q) a b (by linarith) h1
    have h2 := two_div_le_half hθ
    have hπ1 : 1 - pairProb G q a b x.1 s ≠ 0 := by linarith
    rw [heat_sum_fun s x (fun c => if c = a ∨ c = b then (1 : ℝ) else
      (2 / θ - pairProb G q a b x.1 s) / (1 - pairProb G q a b x.1 s))]
    rw [pair_split]
    have hP : (0 : ℝ) < palette G q x.1 s := by linarith
    set k : ℝ := ((((avail G (unifList q) x.1 s).filter fun c => c = a ∨ c = b).card : ℕ) : ℝ)
      with hk
    set P : ℝ := (palette G q x.1 s : ℝ) with hPdef
    have hπk : pairProb G q a b x.1 s = k / P := rfl
    rw [hπk] at hπ1 ⊢
    apply le_of_eq
    have hkP : P - k ≠ 0 := by
      intro h0
      apply hπ1
      rw [show k = P by linarith, div_self hP.ne']
      ring
    field_simp
    ring
  · simp only [if_neg h1, Finset.sum_const_zero]
    positivity

private theorem markedStep_sum_same (a b : ℕ) {θ : ℝ} (hθ : 4 ≤ θ) (s : W) (x : St G q)
    {M : Finset W} (hM : s ∉ M) : ∑ z, markedStep G q a b θ s (x, M) (z, M) ≤ 1 - 2 / θ := by
  have hne : M ≠ insert s M := fun h => hM (h ▸ Finset.mem_insert_self s M)
  have h2 := two_div_le_half hθ
  unfold markedStep
  dsimp only
  by_cases h1 : θ ≤ (palette G q x.1 s : ℝ)
  · simp only [if_pos h1, if_neg hne, ↓reduceIte]
    have hπ := pairProb_le' (G := G) (q := q) a b (by linarith) h1
    have hπ1 : 1 - pairProb G q a b x.1 s ≠ 0 := by linarith
    rw [heat_sum_fun s x (fun c => if c = a ∨ c = b then (0 : ℝ) else
      (1 - 2 / θ) / (1 - pairProb G q a b x.1 s))]
    rw [pair_split]
    have hP : (0 : ℝ) < palette G q x.1 s := by linarith
    set k : ℝ := ((((avail G (unifList q) x.1 s).filter fun c => c = a ∨ c = b).card : ℕ) : ℝ)
      with hk
    set P : ℝ := (palette G q x.1 s : ℝ) with hPdef
    have hπk : pairProb G q a b x.1 s = k / P := rfl
    rw [hπk] at hπ1 ⊢
    apply le_of_eq
    have hkP : P - k ≠ 0 := by
      intro h0
      apply hπ1
      rw [show k = P by linarith, div_self hP.ne']
      ring
    field_simp
    ring
  · simp only [if_neg h1, Finset.sum_const_zero]
    linarith

private theorem markedSweep_marks_gen (a b : ℕ) (θ : W → ℝ) (l : List W) (hl : l.Nodup)
    (hθ : ∀ s ∈ l, 4 ≤ θ s) (x : St G q) (M M' : Finset W) (hM : ∀ s ∈ l, s ∉ M) :
    ∑ y, markedSweep G q a b θ l (x, M) (y, M') ≤
      ∏ s ∈ l.toFinset, (if s ∈ M' then 2 / θ s else 1 - 2 / θ s) := by
  induction l generalizing x M with
  | nil =>
    simp only [markedSweep, List.map_nil, chain, kid, List.toFinset_nil, Finset.prod_empty,
      Prod.mk.injEq]
    by_cases hMM : M = M' <;> simp [hMM]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have hs4 := hθ s List.mem_cons_self
    have hθ' : ∀ t ∈ l, 4 ≤ θ t := fun t ht => hθ t (List.mem_cons_of_mem s ht)
    have hsM : s ∉ M := hM s List.mem_cons_self
    set P := ∏ t ∈ l.toFinset, (if t ∈ M' then 2 / θ t else 1 - 2 / θ t) with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun t ht => by
      have h4 := hθ' t (List.mem_toFinset.mp ht)
      have h2 := two_div_le_half h4
      have h3 : 0 < 2 / θ t := by apply div_pos <;> linarith
      split_ifs <;> linarith
    set N₀ := if s ∈ M' then insert s M else M with hN₀
    simp_rw [markedSweep_cons']
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have key : ∀ p : St G q × Finset W,
        markedStep G q a b (θ s) s (x, M) p * ∑ y, markedSweep G q a b θ l p (y, M') ≤
          if p.2 = N₀ then markedStep G q a b (θ s) s (x, M) p * P else 0 := by
      rintro ⟨z, N⟩
      have hst0 := markedStep_nonneg' a b hs4 s (x, M) (z, N)
      by_cases h0 : markedStep G q a b (θ s) s (x, M) (z, N) = 0
      · rw [h0]; simp
      obtain ⟨_, _, hN, _⟩ := markedStep_ne_zero' h0
      have hNl : ∀ t ∈ l, t ∉ N := by
        intro t ht
        have htM := hM t (List.mem_cons_of_mem s ht)
        rcases hN with rfl | rfl
        · rw [Finset.mem_insert]
          rintro (rfl | h)
          · exact hl.1 ht
          · exact htM h
        · exact htM
      by_cases hS0 : ∑ y, markedSweep G q a b θ l (z, N) (y, M') = 0
      · rw [hS0, mul_zero]
        split_ifs
        · positivity
        · exact le_refl 0
      obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
      obtain ⟨i1, i2, _, _⟩ := markedSweep_support a b θ l hl.2 hy
      have hNN : N = N₀ := by
        rw [hN₀]
        split_ifs with hsM'
        · rcases hN with h | h
          · exact h
          · exfalso
            have := i2 hsM'
            rw [Finset.mem_union, List.mem_toFinset] at this
            rcases this with h' | h'
            · exact hsM (h ▸ h')
            · exact hl.1 h'
        · rcases hN with h | h
          · exfalso; exact hsM' (i1 (h ▸ Finset.mem_insert_self s M))
          · exact h
      dsimp only
      rw [if_pos hNN]
      exact mul_le_mul_of_nonneg_left (ih hl.2 hθ' z N hNl) hst0
    refine (Finset.sum_le_sum fun p _ => key p).trans ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_mul]
    rw [List.toFinset_cons, Finset.prod_insert (fun h => hl.1 (List.mem_toFinset.mp h))]
    apply mul_le_mul_of_nonneg_right _ hP0
    rw [hN₀]
    split_ifs with hsM'
    · exact markedStep_sum_insert a b hs4 s x M
    · exact markedStep_sum_same a b hs4 s x hsM

/-- The marks are dominated by independent Bernoulli(`2/θ_s`) marks. -/
theorem markedSweep_marks (a b : ℕ) (θ : W → ℝ) (l : List W) (hl : l.Nodup)
    (hθ : ∀ s ∈ l, 4 ≤ θ s) (x : St G q) (M' : Finset W) :
    ∑ y, markedSweep G q a b θ l (x, ∅) (y, M') ≤
      ∏ s ∈ l.toFinset, (if s ∈ M' then 2 / θ s else 1 - 2 / θ s) := by
  exact markedSweep_marks_gen a b θ l hl hθ x ∅ M' (fun _ _ => Finset.notMem_empty _)

/-- Marks lie in the visited sites, and every visited site finally coloured in
the pair is marked. -/
theorem markedSweep_users (a b : ℕ) (θ : W → ℝ) (l : List W) (hl : l.Nodup)
    {x y : St G q} {M' : Finset W} (h : markedSweep G q a b θ l (x, ∅) (y, M') ≠ 0) :
    M' ⊆ l.toFinset ∧ ∀ s ∈ l, (y.1 s = a ∨ y.1 s = b) → s ∈ M' := by
  obtain ⟨_, i2, i3, _⟩ := markedSweep_support a b θ l hl h
  exact ⟨by simpa using i2, i3⟩

omit [Fintype W] in
/-- Product-measure mass of the event "no mark in `T`". -/
private theorem powerset_disjoint_sum (S T : Finset W) (hT : T ⊆ S) (p : W → ℝ) :
    ∑ M ∈ S.powerset,
        (if Disjoint T M then ∏ s ∈ S, (if s ∈ M then p s else 1 - p s) else 0) =
      ∏ s ∈ T, (1 - p s) := by
  have h1 : ∏ s ∈ T, (1 - p s) = ∏ s ∈ S, ((if s ∈ T then 0 else p s) + (1 - p s)) := by
    have : ∀ s, ((if s ∈ T then 0 else p s) + (1 - p s)) = if s ∈ T then 1 - p s else 1 := by
      intro s; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.mem_powerset] at hM
  have hw : ∏ s ∈ S, (if s ∈ M then p s else 1 - p s) =
      (∏ s ∈ M, p s) * ∏ s ∈ S \ M, (1 - p s) := by
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hM,
      Finset.sdiff_eq_filter]
  split_ifs with hd
  · rw [hw]
    congr 1
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [if_neg (Finset.disjoint_right.mp hd hs)]
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨s, hsT, hsM⟩ := hd
    rw [Finset.prod_eq_zero (f := fun s => if s ∈ T then (0 : ℝ) else p s) hsM (if_pos hsT),
      zero_mul]

/-- The mean number of clean rows under the product measure. -/
private theorem mean_clean (S Y : Finset W) (p : W → ℝ) :
    ∑ M ∈ S.powerset, (∏ s ∈ S, (if s ∈ M then p s else 1 - p s)) *
      (((Y.filter fun y => Disjoint (G.neighborFinset y ∩ S) M).card : ℕ) : ℝ) =
      ∑ y ∈ Y, ∏ s ∈ G.neighborFinset y ∩ S, (1 - p s) := by
  have e : ∀ M : Finset W,
      (((Y.filter fun y => Disjoint (G.neighborFinset y ∩ S) M).card : ℕ) : ℝ) =
        ∑ y ∈ Y, if Disjoint (G.neighborFinset y ∩ S) M then (1 : ℝ) else 0 := by
    intro M; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← powerset_disjoint_sum S _ Finset.inter_subset_right p]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs <;> ring

/-- The reverse Markov inequality. -/
private theorem reverse_markov {α : Type*} (T : Finset α) (w c : α → ℝ) (β Q : ℝ)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 16) (hQ : 0 < Q)
    (hw0 : ∀ M ∈ T, 0 ≤ w M) (htot : ∑ M ∈ T, w M = 1) (hc : ∀ M ∈ T, c M ≤ 2 * Q)
    (hE : 12 * β * Q ≤ ∑ M ∈ T, w M * c M) :
    ∑ M ∈ T with c M < 4 * β * Q, w M ≤ 1 - 4 * β := by
  set A := ∑ M ∈ T with c M < 4 * β * Q, w M with hA
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun M => c M < 4 * β * Q) w
  have hsplit2 := Finset.sum_filter_add_sum_filter_not T (fun M => c M < 4 * β * Q)
    (fun M => w M * c M)
  have h1 : ∑ M ∈ T with c M < 4 * β * Q, w M * c M ≤
      ∑ M ∈ T with c M < 4 * β * Q, w M * (4 * β * Q) := by
    refine Finset.sum_le_sum fun M hM => ?_
    rw [Finset.mem_filter] at hM
    exact mul_le_mul_of_nonneg_left hM.2.le (hw0 M hM.1)
  have h2 : ∑ M ∈ T with ¬ c M < 4 * β * Q, w M * c M ≤
      ∑ M ∈ T with ¬ c M < 4 * β * Q, w M * (2 * Q) := by
    refine Finset.sum_le_sum fun M hM => ?_
    rw [Finset.mem_filter] at hM
    exact mul_le_mul_of_nonneg_left (hc M hM.1) (hw0 M hM.1)
  rw [← Finset.sum_mul] at h1 h2
  have hle : 12 * β * Q ≤ A * (4 * β * Q) + (1 - A) * (2 * Q) := by
    have : ∑ M ∈ T with ¬ c M < 4 * β * Q, w M = 1 - A := by linarith
    rw [← this]
    linarith
  have h' : 12 * β - 4 * β * A - 2 + 2 * A ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hQ hcon]
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos (sub_pos.mpr hcon) (show (0 : ℝ) < 2 - 4 * β by linarith), sq_nonneg β]

private theorem one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have he := Real.add_one_le_exp (2 * x)
  have hprod : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]; simp
  have e0 : 0 < Real.exp (-2 * x) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left he e0.le, mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 / 2 - x)]

private theorem roundFloor_ge (D : Data G q) (hS : Scale D) (s : W) : 4 ≤ roundFloor D s := by
  unfold roundFloor
  have h1 := D.aMin_le_floor s
  have h2 := hS.floor_q
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

/-- The product-measure estimate for clean rows. -/
theorem clean_tail (D : Data G q) (hS : Scale D) (i : Fin D.F.N) :
    ∑ M ∈ D.F.S.powerset with (clean D i M : ℝ) < 4 * beta D * q,
      ∏ s ∈ D.F.S, (if s ∈ M then 2 / roundFloor D s else 1 - 2 / roundFloor D s) ≤
        1 - 4 * beta D := by
  have hq1 := hS.q_large
  have hq : (0 : ℝ) < q := by
    have : (1000 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hRF := roundFloor_ge D hS
  have hp0 : ∀ s, 0 ≤ 2 / roundFloor D s := fun s => by have := hRF s; positivity
  have hp1 : ∀ s, 2 / roundFloor D s ≤ 1 / 2 := fun s => two_div_le_half (hRF s)
  have hβ0 := beta_pos D
  have hβ1 := beta_le D
  have hη := D.F.ηsmall
  have hηp := D.F.ηpos
  have hYhi : ((D.F.Y i).card : ℝ) ≤ 2 * q := by
    have := D.F.size_hi i; nlinarith
  have hYlo := D.F.size_lo i
  have hL := L0_pos D
  have hrow : ∀ y, Real.exp (-2 * ell D y) ≤
      ∏ s ∈ G.neighborFinset y ∩ D.F.S, (1 - 2 / roundFloor D s) := by
    intro y
    unfold ell
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun s _ => (Real.exp_pos _).le)
      (fun s _ => one_sub_ge_exp (hp0 s) (hp1 s))
  have hell0 : ∀ y, 0 ≤ ell D y := fun y => Finset.sum_nonneg fun s _ => hp0 s
  have hcard : (((D.F.Y i).filter fun y => ell D y ≤ 8 * L0 D).card : ℝ) +
      (((D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D).card : ℝ) = (D.F.Y i).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (fun y => ell D y ≤ 8 * L0 D)
      (s := D.F.Y i)
  have hB'sum : (((D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D).card : ℝ) * (8 * L0 D) ≤
      L0 D * q := by
    calc (((D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D).card : ℝ) * (8 * L0 D)
        = ∑ y ∈ (D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D, 8 * L0 D := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ (D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D, ell D y :=
          Finset.sum_le_sum fun y hy => le_of_lt (not_le.mp (Finset.mem_filter.mp hy).2)
      _ ≤ ∑ y ∈ D.F.Y i, ell D y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ => hell0 y
      _ ≤ L0 D * q := broad_sum D (by omega) i
  have hB' : (((D.F.Y i).filter fun y => ¬ ell D y ≤ 8 * L0 D).card : ℝ) * 8 ≤ q := by
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_right (not_le.mp hc) hL]
  have hBcard : 3 * (q : ℝ) / 4 ≤ (((D.F.Y i).filter fun y => ell D y ≤ 8 * L0 D).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hη hq.le]
  have hmean : 12 * beta D * q ≤
      ∑ y ∈ D.F.Y i, ∏ s ∈ G.neighborFinset y ∩ D.F.S, (1 - 2 / roundFloor D s) := by
    calc 12 * beta D * q
        ≤ ∑ y ∈ (D.F.Y i).filter fun y => ell D y ≤ 8 * L0 D, 16 * beta D := by
          rw [Finset.sum_const, nsmul_eq_mul]; nlinarith
      _ ≤ ∑ y ∈ (D.F.Y i).filter fun y => ell D y ≤ 8 * L0 D, Real.exp (-2 * ell D y) :=
          Finset.sum_le_sum fun y hy => by
            have h := (Finset.mem_filter.mp hy).2
            have : 16 * beta D = Real.exp (-16 * L0 D) := by unfold beta; ring
            rw [this]
            exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∑ y ∈ D.F.Y i, Real.exp (-2 * ell D y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ => (Real.exp_pos _).le
      _ ≤ _ := Finset.sum_le_sum fun y _ => hrow y
  have htot : ∑ M ∈ D.F.S.powerset,
      ∏ s ∈ D.F.S, (if s ∈ M then 2 / roundFloor D s else 1 - 2 / roundFloor D s) = 1 := by
    have := powerset_disjoint_sum D.F.S ∅ (Finset.empty_subset _)
      (fun s => 2 / roundFloor D s)
    simpa using this
  refine reverse_markov D.F.S.powerset
    (fun M => ∏ s ∈ D.F.S, (if s ∈ M then 2 / roundFloor D s else 1 - 2 / roundFloor D s))
    (fun M => (clean D i M : ℝ)) (beta D) q hβ0 hβ1 hq ?_ htot ?_ ?_
  · intro M _
    exact Finset.prod_nonneg fun s _ => by
      have := hp0 s; have := hp1 s; split_ifs <;> linarith
  · intro M _
    have : clean D i M ≤ (D.F.Y i).card := Finset.card_filter_le _ _
    have : (clean D i M : ℝ) ≤ (D.F.Y i).card := by exact_mod_cast this
    linarith
  · refine hmean.trans (le_of_eq ?_)
    exact (mean_clean D.F.S (D.F.Y i) (fun s => 2 / roundFloor D s)).symm

/-- On a nonzero path of the marked sweep, a non-broad `Y_i` forces few clean rows. -/
private theorem clean_of_not_broad (D : Data G q) (a b : ℕ) (i : Fin D.F.N) (x : St G q)
    (hT : (incidence G D.F a b i x.1 : ℝ) ≤ beta D * q) {y : St G q} {M' : Finset W}
    (h : markedSweep G q a b (roundFloor D) (order D) (x, ∅) (y, M') ≠ 0)
    (hnb : ¬ Broad G q (beta D) (D.F.Y i) a b y.1) : (clean D i M' : ℝ) < 4 * beta D * q := by
  have hl : (order D).Nodup := Finset.nodup_toList _
  have hmemS : ∀ v, v ∈ order D ↔ v ∈ D.F.S := fun v => Finset.mem_toList
  have hβq : 0 ≤ beta D * q := mul_nonneg (beta_pos D).le (Nat.cast_nonneg q)
  by_contra hc
  push Not at hc
  apply hnb
  obtain ⟨_, _, hus, hfr⟩ := markedSweep_support a b (roundFloor D) (order D) hl h
  set O := (univ.erase i).biUnion fun j =>
    ((D.F.Y j).filter fun v => x.1 v = a ∨ x.1 v = b).biUnion
      fun v => G.neighborFinset v ∩ D.F.Y i with hO
  have hOcard : (O.card : ℝ) ≤ beta D * q := by
    refine le_trans ?_ hT
    have : O.card ≤ incidence G D.F a b i x.1 := by
      unfold incidence
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (Finset.card_biUnion_le).trans (le_of_eq rfl)
    exact_mod_cast this
  have hperm : ∀ c, (c = a ∨ c = b) →
      beta D * q ≤ ((permits G (D.F.Y i) y.1 c).card : ℝ) := by
    intro c hcab
    have hsub : (D.F.Y i).filter (fun r => Disjoint (G.neighborFinset r ∩ D.F.S) M') ⊆
        permits G (D.F.Y i) y.1 c ∪ O := by
      intro r hr
      rw [Finset.mem_filter] at hr
      by_cases hrO : r ∈ O
      · exact Finset.mem_union_right _ hrO
      apply Finset.mem_union_left
      unfold permits
      rw [Finset.mem_filter]
      refine ⟨hr.1, fun v hvY hadj hyc => ?_⟩
      rcases D.F.cover v with hvS | ⟨j, hvj⟩
      · have hvM : v ∉ M' := Finset.disjoint_left.mp hr.2
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r v).mpr hadj, hvS⟩)
        exact hvM (hus v ((hmemS v).mpr hvS) (by rw [hyc]; exact hcab))
      · have hji : j ≠ i := by rintro rfl; exact hvY hvj
        have hvnS : v ∉ D.F.S := Finset.disjoint_left.mp (D.F.singles j) hvj
        have hyx : y.1 v = x.1 v := hfr v (fun h => hvnS ((hmemS v).mp h))
        apply hrO
        rw [hO, Finset.mem_biUnion]
        refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨v, Finset.mem_filter.mpr ⟨hvj, ?_⟩, ?_⟩
        · rw [← hyx, hyc]; exact hcab
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v r).mpr hadj.symm, hr.1⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (permits G (D.F.Y i) y.1 c) O
    have h3 : (clean D i M' : ℝ) ≤ (permits G (D.F.Y i) y.1 c).card + O.card := by
      unfold clean; exact_mod_cast h1.trans h2
    linarith
  exact ⟨hperm a (Or.inl rfl), hperm b (Or.inr rfl)⟩

/-- `support:sweep`: from every colouring with `T_i^Y ≤ β q`, the sweep survives
with `Y_i` not broad with probability at most `1 - β`. -/
theorem sweep_broad (D : Data G q) (hS : Scale D) (a b : ℕ) (i : Fin D.F.N) (x : St G q)
    (hT : (incidence G D.F a b i x.1 : ℝ) ≤ beta D * q) :
    ∑ y with ¬ Broad G q (beta D) (D.F.Y i) a b y.1, sweep G q (roundFloor D) (order D) x y ≤
      1 - beta D := by
  have hl : (order D).Nodup := Finset.nodup_toList _
  have hθ : ∀ s ∈ order D, 4 ≤ roundFloor D s := fun s _ => roundFloor_ge D hS s
  have hlS : (order D).toFinset = D.F.S := Finset.toList_toFinset _
  have hβ0 := beta_pos D
  calc ∑ y with ¬ Broad G q (beta D) (D.F.Y i) a b y.1, sweep G q (roundFloor D) (order D) x y
      = ∑ y with ¬ Broad G q (beta D) (D.F.Y i) a b y.1,
          ∑ M' : Finset W, markedSweep G q a b (roundFloor D) (order D) (x, ∅) (y, M') := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [markedSweep_marginal a b (roundFloor D) (order D) hl hθ x y ∅
          (fun _ _ => Finset.notMem_empty _)]
    _ = ∑ y with ¬ Broad G q (beta D) (D.F.Y i) a b y.1,
          ∑ M' ∈ D.F.S.powerset with (clean D i M' : ℝ) < 4 * beta D * q,
            markedSweep G q a b (roundFloor D) (order D) (x, ∅) (y, M') := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hnb := (Finset.mem_filter.mp hy).2
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun M' _ hM' => ?_
        by_contra h0
        apply hM'
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, clean_of_not_broad D a b i x hT h0 hnb⟩
        have := (markedSweep_users a b (roundFloor D) (order D) hl h0).1
        rwa [hlS] at this
    _ ≤ ∑ y, ∑ M' ∈ D.F.S.powerset with (clean D i M' : ℝ) < 4 * beta D * q,
            markedSweep G q a b (roundFloor D) (order D) (x, ∅) (y, M') :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ => Finset.sum_nonneg fun M' _ => markedSweep_nonneg a b _ _ hθ _ _
    _ = ∑ M' ∈ D.F.S.powerset with (clean D i M' : ℝ) < 4 * beta D * q,
          ∑ y, markedSweep G q a b (roundFloor D) (order D) (x, ∅) (y, M') :=
        Finset.sum_comm
    _ ≤ ∑ M' ∈ D.F.S.powerset with (clean D i M' : ℝ) < 4 * beta D * q,
          ∏ s ∈ D.F.S, (if s ∈ M' then 2 / roundFloor D s else 1 - 2 / roundFloor D s) :=
        Finset.sum_le_sum fun M' _ => by
          have := markedSweep_marks a b (roundFloor D) (order D) hl hθ x M'
          rwa [hlS] at this
    _ ≤ 1 - 4 * beta D := clean_tail D hS i
    _ ≤ 1 - beta D := by linarith

end

end Endpoint.External.JointSupport
