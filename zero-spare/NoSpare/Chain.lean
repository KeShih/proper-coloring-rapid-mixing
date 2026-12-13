import NoSpare.BlankGap
import NoSpare.Mixing
import SpareOne.KernelProposal

/-! # A sampleable lazy chain for the blank model

One step reads a ticket: a fair holding coin, a uniform vertex `i`, a uniform
label slot (a public label below `p`, or the blank of `i`), and a uniform
residue modulo `M`. The proposed label is applied to the whole two-label
component of `i` when it is an active tree first entered at `i`. A move
into a blank is accepted only on residue zero, so the activity is `1/M`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace NoSpare.Chain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (rank : V → ℕ) (M : ℕ)

/-- Holding coin, vertex, label slot, acceptance residue. -/
abbrev Ticket (V : Type*) (p M : ℕ) := Fin 2 × V × Fin (p + 1) × Fin M

noncomputable section

/-- Slot `p` stands for the private blank of the chosen vertex. -/
def label (i : V) (c : Fin (p + 1)) : ℕ := if c.val < p then c.val else blank p i

/-- One deterministic update. -/
def step (x : V → ℕ) (ω : Ticket V p M) : V → ℕ :=
  if ω.1 = 0 then x
  else if label p ω.2.1 ω.2.2.1 = blank p ω.2.1 ∧ ω.2.2.2.val ≠ 0 then x
  else SpareOne.vertexColorStep G (fullList A p) rank x (ω.2.1, label p ω.2.1 ω.2.2.1)

/-- The transition kernel: the law of one step under a uniform ticket. -/
def kernel (x y : V → ℕ) : ℝ :=
  (∑ ω : Ticket V p M, if step G A p rank M x ω = y then (1 : ℝ) else 0) /
    (Fintype.card (Ticket V p M) : ℝ)

variable {G A p rank M}

theorem step_mem {x : V → ℕ} (hx : x ∈ Ω G (fullList A p)) (ω : Ticket V p M) :
    step G A p rank M x ω ∈ Ω G (fullList A p) := by
  unfold step
  split_ifs
  · exact hx
  · exact hx
  · exact SpareOne.vertexColorStep_mem G (fullList A p) rank hx _

omit [DecidableEq V] in
theorem card_ticket : Fintype.card (Ticket V p M) = 2 * Fintype.card V * (p + 1) * M := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Every label is a legal proposal color for `proposal_count`. -/
theorem label_lt [Nonempty V] (i : V) (c : Fin (p + 1)) :
    label p i c < p + Fintype.card V := by
  unfold label
  split_ifs with h
  · have := Fintype.card_pos (α := V)
    omega
  · exact blank_lt p i

/-- Distinct slots of one vertex carry distinct labels. -/
theorem label_injective (i : V) : Function.Injective (label p i) := by
  intro c c' h
  have hb := blank_ge p i
  have hc := c.isLt
  have hc' := c'.isLt
  unfold label at h
  ext
  split_ifs at h <;> omega

/-- Every color of the full list of `i` is the label of some slot of `i`. -/
theorem exists_label (hA : ∀ v, A v ⊆ range p) {i : V} {ℓ : ℕ} (h : ℓ ∈ fullList A p i) :
    ∃ c : Fin (p + 1), label p i c = ℓ := by
  rcases mem_fullList.mp h with h | h
  · exact ⟨Fin.last p, by simp [label, h]⟩
  · have hlt := mem_range.mp (hA i h)
    exact ⟨⟨ℓ, by omega⟩, by simp [label, hlt]⟩

/-- In a partial coloring, the blank of `j` can only sit at `j`. -/
theorem eq_of_blank (hA : ∀ v, A v ⊆ range p) {z : V → ℕ} (hz : z ∈ Ω G (fullList A p))
    {j k : V} (h : z k = blank p j) : k = j := by
  rcases mem_fullList.mp (((mem_Ω_iff ..).mp hz).1 k) with h' | h'
  · exact blank_injective p (h'.symm.trans h)
  · rw [h] at h'
    exact absurd h' (blank_notMem hA j k)

/-- A proposal that moves to a different state proposes the new color of a changed vertex. -/
theorem vcs_color {x y : V → ℕ} (hne : x ≠ y) {q : V × ℕ}
    (h : SpareOne.vertexColorStep G (fullList A p) rank x q = y) :
    q.2 = y q.1 ∧ x q.1 ≠ y q.1 := by
  unfold SpareOne.vertexColorStep at h
  dsimp only at h
  split at h
  · rename_i hc
    subst h
    exact ⟨(kempeFlip_self G x q.1 q.2).symm, hc.2.2.1⟩
  · exact absurd h hne

/-- A tree flip whose root moves into its blank is a single-site move into the blank. -/
theorem edgeWt_blank (hA : ∀ v, A v ⊆ range p) {x y : V → ℕ}
    (hx : x ∈ Ω G (fullList A p)) (hy : y ∈ Ω G (fullList A p))
    (ht : TreeFlip G univ x y) {i₀ : V} (hi₀ : x i₀ ≠ y i₀) (hb : y i₀ = blank p i₀)
    (a : ℝ) : edgeWt p a x y = wt p a x * a := by
  have hch : ∀ j, x j ≠ y j → j = i₀ := by
    intro j hj
    rcases ht.2 i₀ (mem_filter.mpr ⟨mem_univ _, hi₀⟩) j (mem_filter.mpr ⟨mem_univ _, hj⟩) with
      ⟨_, h⟩ | ⟨h, _⟩
    · exact eq_of_blank hA hy (h.trans hb)
    · exact eq_of_blank hA hx (h.trans hb)
  have hnot : i₀ ∉ blanks p x := by
    rw [mem_blanks]
    intro h
    exact hi₀ (h.trans hb.symm)
  have hU : blanks p x ∪ blanks p y = insert i₀ (blanks p x) := by
    ext j
    simp only [mem_union, mem_insert, mem_blanks]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · by_cases hj : j = i₀
        · exact Or.inl hj
        · right
          by_contra h'
          exact hj (hch j fun e => h' (e.trans h))
    · rintro (rfl | h)
      · exact Or.inr hb
      · exact Or.inl h
  rw [edgeWt, wt, hU, card_insert_of_notMem hnot, pow_succ]

/-- A tree flip whose root does not move into its blank creates no blank. -/
theorem edgeWt_nonblank (hA : ∀ v, A v ⊆ range p) {x y : V → ℕ}
    (hx : x ∈ Ω G (fullList A p)) (hy : y ∈ Ω G (fullList A p))
    (ht : TreeFlip G univ x y) {i₀ : V} (hi₀ : x i₀ ≠ y i₀) (hb : y i₀ ≠ blank p i₀)
    (a : ℝ) : edgeWt p a x y = wt p a x := by
  have hsub : blanks p y ⊆ blanks p x := by
    intro j hj
    rw [mem_blanks] at hj ⊢
    by_contra h'
    have hj' : x j ≠ y j := fun e => h' (e.trans hj)
    rcases ht.2 i₀ (mem_filter.mpr ⟨mem_univ _, hi₀⟩) j (mem_filter.mpr ⟨mem_univ _, hj'⟩) with
      ⟨_, h⟩ | ⟨_, h2⟩
    · have := eq_of_blank hA hy (h.symm.trans hj)
      subst this
      exact hb hj
    · have := eq_of_blank hA hx (h2.symm.trans hj)
      subst this
      exact hi₀ h2.symm
  rw [edgeWt, wt, union_eq_left.mpr hsub]

/-- Off the diagonal, weighted transition rates are symmetric tree-flip rates.
A move into a blank has rate `1/M`; public flips and fillings have rate one. -/
theorem kernel_offdiag [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hr : Function.Injective rank)
    (hM : 0 < M) {x y : V → ℕ} (hx : x ∈ Ω G (fullList A p)) (hy : y ∈ Ω G (fullList A p))
    (hne : x ≠ y) :
    wt p (1 / (M : ℝ)) x * kernel G A p rank M x y =
      (if TreeFlip G univ x y then edgeWt p (1 / (M : ℝ)) x y else 0) /
        (2 * Fintype.card V * (p + 1)) := by
  -- Count the tickets reaching `y`, slot by slot.
  have hsum : (∑ ω : Ticket V p M, if step G A p rank M x ω = y then (1 : ℝ) else 0) =
      ∑ i : V, ∑ c : Fin (p + 1),
        (if SpareOne.vertexColorStep G (fullList A p) rank x (i, label p i c) = y then
          (if label p i c = blank p i then (1 : ℝ) else M) else 0) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (∑ ω : V × Fin (p + 1) × Fin M,
        if step G A p rank M x (0, ω) = y then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun ω _ => by simp [step, hne]
    rw [h0, zero_add, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    by_cases hl : label p i c = blank p i
    · rw [Fintype.sum_eq_single (⟨0, hM⟩ : Fin M)]
      · simp [step, hl]
      · intro r hr
        have hr' : r.val ≠ 0 := fun h => hr (Fin.ext h)
        simp [step, hl, hr', hne]
    · have e : ∀ r : Fin M, (if step G A p rank M x (1, i, c, r) = y then (1 : ℝ) else 0) =
          if SpareOne.vertexColorStep G (fullList A p) rank x (i, label p i c) = y
            then 1 else 0 := fun r => by simp [step, hl]
      rw [sum_congr rfl fun r _ => e r, sum_const, card_univ, Fintype.card_fin, if_neg hl]
      split_ifs <;> simp
  have hcount := SpareOne.proposal_count G (fullList A p) (p + Fintype.card V) rank
    (fullList_subset hA) hr hx hy hne
  set T := (univ ×ˢ range (p + Fintype.card V)).filter
    (fun q => SpareOne.vertexColorStep G (fullList A p) rank x q = y) with hT
  have hhit : ∀ i c, SpareOne.vertexColorStep G (fullList A p) rank x (i, label p i c) = y →
      (i, label p i c) ∈ T := fun i c h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_range.mpr (label_lt i c)⟩, h⟩
  have hcard : (Fintype.card (Ticket V p M) : ℝ) = 2 * Fintype.card V * (p + 1) * M := by
    rw [card_ticket]
    push_cast
    ring
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold kernel
  rw [hsum, hcard]
  by_cases ht : TreeFlip G univ x y
  · rw [if_pos ht] at hcount ⊢
    obtain ⟨q₀, hq₀⟩ := card_eq_one.mp hcount
    have hq₀y : SpareOne.vertexColorStep G (fullList A p) rank x q₀ = y := by
      have : q₀ ∈ T := by
        rw [hq₀]
        exact mem_singleton_self _
      exact (mem_filter.mp this).2
    obtain ⟨hc₀, hi₀⟩ := vcs_color hne hq₀y
    obtain ⟨i₀, ℓ₀⟩ := q₀
    dsimp only at hc₀ hi₀
    subst hc₀
    obtain ⟨c₀, hlab⟩ := exists_label hA (((mem_Ω_iff ..).mp hy).1 i₀)
    have hval : (∑ i : V, ∑ c : Fin (p + 1),
        (if SpareOne.vertexColorStep G (fullList A p) rank x (i, label p i c) = y then
          (if label p i c = blank p i then (1 : ℝ) else M) else 0)) =
        if y i₀ = blank p i₀ then (1 : ℝ) else M := by
      rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (i₀, c₀)]
      · dsimp only
        rw [hlab, if_pos hq₀y]
      · rintro ⟨i, c⟩ hic
        dsimp only
        rw [if_neg]
        intro h
        have hm := hhit i c h
        rw [hq₀, mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hl⟩ := hm
        exact hic (by rw [label_injective i (hl.trans hlab.symm)])
    rw [hval]
    by_cases hb : y i₀ = blank p i₀
    · rw [if_pos hb, edgeWt_blank hA hx hy ht hi₀ hb]
      field_simp
    · rw [if_neg hb, edgeWt_nonblank hA hx hy ht hi₀ hb]
      field_simp
  · rw [if_neg ht] at hcount ⊢
    have hT0 := card_eq_zero.mp hcount
    have hz : (∑ i : V, ∑ c : Fin (p + 1),
        (if SpareOne.vertexColorStep G (fullList A p) rank x (i, label p i c) = y then
          (if label p i c = blank p i then (1 : ℝ) else M) else 0)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun c _ => by
        rw [if_neg]
        intro h
        have := hhit i c h
        rw [hT0] at this
        simp at this
    rw [hz]
    simp

theorem card_ticket_pos [Nonempty V] (hM : 0 < M) :
    (0 : ℝ) < Fintype.card (Ticket V p M) := by
  rw [card_ticket]
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos Fintype.card_pos) p.succ_pos) hM

/-- The kernel is lazy and reversible for the blank weights. -/
theorem lazy [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hr : Function.Injective rank)
    (hM : 0 < M) :
    Lazy (Ω G (fullList A p)) (wt p (1 / (M : ℝ))) (kernel G A p rank M) := by
  have hcard := card_ticket_pos (V := V) (p := p) hM
  have ha : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  refine ⟨fun x _ => wt_pos ha p x, ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hcard.le
  · intro x hx
    unfold kernel
    rw [← sum_div, sum_comm]
    have e : ∀ ω : Ticket V p M, (∑ y ∈ Ω G (fullList A p),
        if step G A p rank M x ω = y then (1 : ℝ) else 0) = 1 := fun ω => by
      rw [sum_ite_eq, if_pos (step_mem hx ω)]
    rw [sum_congr rfl fun ω _ => e ω, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard.ne'
  · intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      rfl
    · rw [kernel_offdiag hA hr hM hx hy hxy, kernel_offdiag hA hr hM hy hx (Ne.symm hxy)]
      congr 1
      by_cases ht : TreeFlip G univ x y
      · rw [if_pos ht, if_pos ht.symm, edgeWt, edgeWt, union_comm]
      · rw [if_neg ht, if_neg fun h => ht h.symm]
  · intro x _
    unfold kernel
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (∑ ω : V × Fin (p + 1) × Fin M,
        if step G A p rank M x (0, ω) = x then (1 : ℝ) else 0) =
        (Fintype.card V : ℝ) * (p + 1) * M := by
      simp [step]
      ring
    have h1 : 0 ≤ ∑ ω : V × Fin (p + 1) × Fin M,
        if step G A p rank M x (1, ω) = x then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [h0, le_div_iff₀ hcard, card_ticket]
    push_cast
    nlinarith

/-- Spectral gap `a / (2 n (p+1))` at activity `a = 1/M`. -/
theorem gap [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    (hr : Function.Injective rank) (hM : 0 < M) :
    WGap (Ω G (fullList A p)) (wt p (1 / (M : ℝ))) (kernel G A p rank M)
      (1 / (M : ℝ) / (2 * Fintype.card V * (p + 1))) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have ha : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr hMr
  have ha1 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMr]
    exact_mod_cast hM
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < 2 * Fintype.card V * (p + 1) := by positivity
  unfold WGap
  intro F
  have hbp := blank_poincare (G := G) hA hd ha ha1 F
  unfold Z at hbp
  have hrhs : ∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
      wt p (1 / (M : ℝ)) x * kernel G A p rank M x y * (F x - F y) ^ 2 =
      (∑ x ∈ Ω G (fullList A p), ∑ y ∈ Ω G (fullList A p),
        (if TreeFlip G univ x y then edgeWt p (1 / (M : ℝ)) x y else 0) * (F x - F y) ^ 2) /
        (2 * Fintype.card V * (p + 1)) := by
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_div]
    refine sum_congr rfl fun y hy => ?_
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [kernel_offdiag hA hr hM hx hy hxy]
      ring
  rw [hrhs]
  calc _ = (1 / (M : ℝ) * (∑ x ∈ Ω G (fullList A p), wt p (1 / (M : ℝ)) x * F x ^ 2 -
        (∑ x ∈ Ω G (fullList A p), wt p (1 / (M : ℝ)) x * F x) ^ 2 /
          ∑ x ∈ Ω G (fullList A p), wt p (1 / (M : ℝ)) x)) /
        (2 * Fintype.card V * (p + 1)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hbp hD.le
    _ = _ := by ring

/-- Event bound from the all-blank start. -/
theorem event_bound [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    (hr : Function.Injective rank) (hM : 0 < M) {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : 2 * Fintype.card V * (p + 1) * M *
      (Fintype.card V * Real.log (((p : ℝ) + 1) * M) + 2 * Real.log (1 / η)) ≤ t)
    (E : (V → ℕ) → Prop) [DecidablePred E] :
    |(∑ y ∈ Ω G (fullList A p),
        markovPow (Ω G (fullList A p)) (kernel G A p rank M) t (blank p) y *
          (if E y then 1 else 0)) -
      (∑ y ∈ Ω G (fullList A p), if E y then wt p (1 / (M : ℝ)) y else 0) /
        Z G A p (1 / (M : ℝ))| ≤ η := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr hMr
  have ha1 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMr]
    exact hM1
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD1 : (1 : ℝ) ≤ 2 * Fintype.card V * (p + 1) := by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hD : (0 : ℝ) < 2 * Fintype.card V * (p + 1) := by linarith
  have hγ : 0 < 1 / (M : ℝ) / (2 * Fintype.card V * (p + 1)) := div_pos ha hD
  have hγ1 : 1 / (M : ℝ) / (2 * Fintype.card V * (p + 1)) ≤ 1 := by
    rw [div_le_one hD]
    linarith
  have hlog := log_Z_div_wt_le G hA ha ha1 (blank p)
  rw [show ((p : ℝ) + 1) / (1 / (M : ℝ)) = ((p : ℝ) + 1) * M by field_simp] at hlog
  have ht' : (Real.log (Z G A p (1 / (M : ℝ)) / wt p (1 / (M : ℝ)) (blank (V := V) p)) +
      2 * Real.log (1 / η)) / (1 / (M : ℝ) / (2 * Fintype.card V * (p + 1))) ≤ t := by
    rw [show ∀ u : ℝ, u / (1 / (M : ℝ) / (2 * Fintype.card V * (p + 1))) =
        2 * Fintype.card V * (p + 1) * M * u from fun u => by field_simp]
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact Lazy.event_bias (lazy hA hr hM) (gap hA hd hr hM) hγ hγ1 (allBlank_mem G A p) hη ht' E

end
end NoSpare.Chain
