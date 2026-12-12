import Endpoint.External.RouteRecordsChain
import Endpoint.External.RouteProbabilityLive
import Endpoint.External.ReconstructionChain

/-! # Reverse kernels of the actual route chain

Every step of the route chain gets a label recording what the reconstruction
needs: a draw records its site and old colour, a compression records the
island, the original and the retained supports, the donor step records the
vector, a replacement records the island and its pair. The reverse kernel of a
label restores the old colour, redraws the island with its original support
at the present exterior (`redraw`), forgets the vector, or applies the
involution of the replacement. Each forward step is dominated by the factor of
its label times its reverse kernel (`kernel_le`): `2/A` for a draw,
`ω = ∏ C/(D_v + 1)` over the deleted users for a compression
(`route:reverse`), `e^{m'/4} (8/M₀)^{m'}` for the donor vector
(`route:vector`), and one for the deterministic steps. With `record_bound`
this is `route:record` for the actual routes.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor Endpoint.External.Route
  Endpoint.External.Compression Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- Step labels. -/
inductive Label (W : Type u) where
  | draw (v : W) (o : ℕ)
  | redraw (a b : ℕ) (Y A B A' B' : Finset W)
  | vector (v : List (ℕ × ℕ))
  | swap (a b : ℕ) (Y : Finset W) (e : ℕ × ℕ)
  | stay
  deriving DecidableEq

variable (G q) in
/-- The factor of a label. -/
noncomputable def factor (A : ℕ) : Label W → ℝ
  | .draw _ _ => 2 / A
  | .redraw _ _ Y A B A' B' =>
      islandFactor G Y releaseC.{u} (A \ A') * islandFactor G Y releaseC.{u} (B \ B')
  | .vector v => Real.exp ((v.length : ℝ) / 4) * (8 / (((q : ℝ) - 2) * ((q : ℝ) - 3))) ^ v.length
  | .swap .. => 1
  | .stay => 1

variable (G q) in
open scoped Classical in
/-- The reverse kernel of a label, from the later state `t` to the earlier state `s`. -/
noncomputable def revKernel : Label W → State W → State W → ℝ
  | .draw v o, t, s => if s = (recolor t.1 v o, t.2) then 1 else 0
  | .redraw a b Y A B _ _, t, s =>
      if s.2 = t.2 then redraw G (unifList q) Y a b A B t.1 s.1 else 0
  | .vector _, t, s => if s = (t.1, []) then 1 else 0
  | .swap a b Y e, t, s =>
      if s = (fun w => if w ∈ Y then donorSwap a b e (t.1 w) else t.1 w, t.2) then 1 else 0
  | .stay, t, s => if s = t then 1 else 0


private lemma ind_sum_le {α : Type*} (F : Finset α) (c : α) [DecidablePred (· = c)] :
    ∑ s ∈ F, (if s = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (F.filter (· = c)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [hx.2, hy.2]
  exact_mod_cast this

theorem revKernel_nonneg (x : Label W) (t s : State W) : 0 ≤ revKernel G q x t s := by
  cases x <;> simp only [revKernel] <;> split_ifs <;> first | exact redraw_nonneg _ _ _ _ _ _ _ _ | norm_num

theorem revKernel_row (x : Label W) (t : State W) (F : Finset (State W)) :
    ∑ s ∈ F, revKernel G q x t s ≤ 1 := by
  cases x with
  | draw v o => exact ind_sum_le F _
  | vector v => exact ind_sum_le F _
  | swap a b Y e => exact ind_sum_le F _
  | stay => exact ind_sum_le F _
  | redraw a b Y A B A' B' =>
    simp only [revKernel]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (g := Prod.fst) (f := fun y => redraw G (unifList q) Y a b A B t.1 y)]
    · exact redraw_row_sum _ _ _ _ _ _ _ _
    · intro x hx y hy hxy
      rw [Finset.coe_filter] at hx hy
      exact Prod.ext hxy (hx.2.trans hy.2.symm)

theorem factor_nonneg (A : ℕ) (hq : 4 ≤ q) (x : Label W) : 0 ≤ factor G q A x := by
  have hK : (0 : ℝ) ≤ releaseC.{u} := le_of_lt releaseC_pos
  have hI : ∀ (Y S : Finset W), 0 ≤ islandFactor G Y releaseC.{u} S := fun Y S =>
    Finset.prod_nonneg fun _ _ => div_nonneg hK (by positivity)
  cases x with
  | draw v o => simp only [factor]; positivity
  | redraw a b Y A B A' B' => exact mul_nonneg (hI _ _) (hI _ _)
  | vector v =>
    simp only [factor]
    have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (0 : ℝ) < ((q : ℝ) - 2) * ((q : ℝ) - 3) := by nlinarith
    positivity
  | swap => simp [factor]
  | stay => simp [factor]

private lemma reach_zero {σ : Type*} [DecidableEq σ] (C : UChain σ) {s₀ s : σ}
    (h : C.Reach s₀ 0 s) : s = s₀ := by
  obtain ⟨l, hl, rfl⟩ := h
  simp only [UChain.runs, Finset.mem_singleton] at hl
  subst hl
  rfl

private lemma reach_succ {σ : Type*} [DecidableEq σ] (C : UChain σ) {s₀ t : σ} {k : ℕ}
    (h : C.Reach s₀ (k + 1) t) : ∃ s, C.Reach s₀ k s ∧ t ∈ C.opts k s := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨UChain.stateAt s₀ l k, ⟨l.take k, C.take_mem_runs hl (Nat.le_succ k), ?_⟩, ?_⟩
  · exact UChain.stateAt_take le_rfl
  · have := C.step_mem hl (j := k) (Nat.lt_succ_self k)
    rwa [Nat.zero_add] at this

private lemma one_div_le_two_div {A n : ℕ} (hA : 0 < A) (h : A ≤ 2 * n) :
    1 / (n : ℝ) ≤ 2 / A := by
  have hn : 0 < n := by omega
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (A : ℝ) ≤ 2 * n := by exact_mod_cast h
  rw [div_le_div_iff₀ hn' hA']
  linarith

namespace Setup

variable {P : BlockPartition G q} (S : Setup P)

open scoped Classical in
/-- The label of the step at time `k` from `st` to `st'`. -/
noncomputable def label (k : ℕ) (st st' : State W) : Label W :=
  if h₁ : k < S.bList.length then .draw S.bList[k] (st.1 S.bList[k])
  else if h₂ : k - S.bList.length < S.sList.length then
    .draw S.sList[k - S.bList.length] (st.1 S.sList[k - S.bList.length])
  else if h₃ : k - S.tC < S.m then
    if 127 < (S.zA ⟨k - S.tC, h₃⟩).card + (S.zB ⟨k - S.tC, h₃⟩).card then
      .redraw S.a S.b (S.Y ⟨k - S.tC, h₃⟩) (S.zA ⟨k - S.tC, h₃⟩) (S.zB ⟨k - S.tC, h₃⟩)
        (S.RA ⟨k - S.tC, h₃⟩) (S.RB ⟨k - S.tC, h₃⟩)
    else .stay
  else if k = S.tD then .vector st'.2
  else if k < S.tR then
    if h : (S.pending st.1 st.2).Nonempty then
      .draw ((S.pending st.1 st.2).min' h) (st.1 ((S.pending st.1 st.2).min' h))
    else .stay
  else if h₅ : k - S.tR < S.m' then .swap S.a S.b (S.DY ⟨k - S.tR, h₅⟩) (pairOf st.2 (k - S.tR))
  else .stay


private lemma tC_eq : S.tC = S.bList.length + S.sList.length := rfl
private lemma tD_eq : S.tD = S.bList.length + S.sList.length + S.m := rfl

private lemma opts_snd {k : ℕ} {st st' : State W} (hk : k ≠ S.tD) (h : st' ∈ S.opts k st) :
    st'.2 = st.2 := by
  unfold opts at h
  split_ifs at h <;> simp only [Finset.mem_image, Finset.mem_singleton] at h
  all_goals (obtain ⟨_, _, rfl⟩ := h; rfl)

private lemma snd_nil {k : ℕ} (hk : k ≤ S.tD) {st : State W} (h : S.chain.Reach S.init k st) :
    st.2 = [] := by
  induction k generalizing st with
  | zero => rw [reach_zero _ h]; rfl
  | succ k ih =>
    obtain ⟨s, hs, hst⟩ := reach_succ _ h
    rw [S.opts_snd (by omega) hst]
    exact ih (by omega) hs

open scoped Classical in
private lemma opts_tD (st : State W) :
    S.opts S.tD st = (S.goodVectors st.1).image fun v => (st.1, List.ofFn v) := by
  have h1 : ¬ S.tD < S.bList.length := by rw [tD_eq]; omega
  have h2 : ¬ S.tD - S.bList.length < S.sList.length := by rw [tD_eq]; omega
  have h3 : ¬ S.tD - S.tC < S.m := by rw [tD_eq, tC_eq]; omega
  unfold opts
  rw [dif_neg h1, dif_neg h2, dif_neg h3, if_pos rfl]

private lemma snd_good (n : ℕ) {st : State W} (h : S.chain.Reach S.init (S.tD + 1 + n) st) :
    st.2.length = S.m' ∧ ∀ e ∈ st.2, e ∈ donorPairs q S.a S.b := by
  induction n generalizing st with
  | zero =>
    obtain ⟨s, -, hst⟩ := reach_succ _ h
    change st ∈ S.opts S.tD s at hst
    rw [opts_tD, Finset.mem_image] at hst
    obtain ⟨v, hv, rfl⟩ := hst
    refine ⟨List.length_ofFn, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    classical
    unfold goodVectors at hv
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    exact (Finset.mem_filter.mp (hv.1 i)).1
  | succ n ih =>
    obtain ⟨s, hs, hst⟩ := reach_succ _ (k := S.tD + 1 + n) h
    rw [S.opts_snd (by omega) hst]
    exact ih hs

private lemma proper_update {x : W → ℕ} (hx : x ∈ Ω G (unifList q)) {v : W} {c : ℕ} (hc : c < q)
    (hadj : ∀ w, G.Adj v w → x w ≠ c) : recolor x v c ∈ Ω G (unifList q) := by
  unfold recolor
  rw [mem_Ω_iff] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  constructor
  · intro w
    by_cases hw : w = v
    · subst hw
      simp [unifList, hc]
    · rw [Function.update_of_ne hw]
      exact h1 w
  · intro u w huw
    by_cases hu : u = v
    · subst hu
      have hw : w ≠ u := (G.ne_of_adj huw).symm
      rw [Function.update_self, Function.update_of_ne hw]
      exact (hadj w huw).symm
    · by_cases hw : w = v
      · subst hw
        rw [Function.update_self, Function.update_of_ne hu]
        exact hadj u huw.symm
      · rw [Function.update_of_ne hu, Function.update_of_ne hw]
        exact h2 u w huw

private lemma diff_mono {k : ℕ} {w : W}
    (h : w ∈ S.bList.take k ∨ w ∈ S.sList.take (k - S.bList.length) ∨
      ∃ i : Fin S.m, S.tC + i.val < k ∧ w ∈ S.Y i) :
    w ∈ S.bList.take (k + 1) ∨ w ∈ S.sList.take (k + 1 - S.bList.length) ∨
      ∃ i : Fin S.m, S.tC + i.val < k + 1 ∧ w ∈ S.Y i := by
  rcases h with h | h | ⟨i, hi, hw⟩
  · exact Or.inl (List.take_subset_take_left _ (Nat.le_succ k) h)
  · exact Or.inr (Or.inl (List.take_subset_take_left _ (by omega) h))
  · exact Or.inr (Or.inr ⟨i, by omega, hw⟩)

private lemma getElem_mem_take {α : Type*} (l : List α) (i : ℕ) (h : i < l.length) :
    l[i] ∈ l.take (i + 1) := by
  exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

private lemma inv_reach (hS : S.Valid) {k : ℕ} (hk : k ≤ S.tD) {st : State W}
    (h : S.chain.Reach S.init k st) :
    st.1 ∈ Ω G (unifList q) ∧ ∀ w, st.1 w ≠ S.X w →
      w ∈ S.bList.take k ∨ w ∈ S.sList.take (k - S.bList.length) ∨
        ∃ i : Fin S.m, S.tC + i.val < k ∧ w ∈ S.Y i := by
  induction k generalizing st with
  | zero =>
    rw [reach_zero _ h]
    exact ⟨hS.proper, fun w hw => absurd rfl hw⟩
  | succ k ih =>
    obtain ⟨s, hs, hst⟩ := reach_succ _ h
    obtain ⟨hsΩ, hsd⟩ := ih (by omega) hs
    change st ∈ S.opts k s at hst
    unfold opts at hst
    by_cases h₁ : k < S.bList.length
    · rw [dif_pos h₁] at hst
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hst
      unfold clearChoices at hc
      rw [Finset.mem_sdiff] at hc
      obtain ⟨hcav, hcn⟩ := hc
      unfold avail at hcav
      rw [Finset.mem_filter] at hcav
      refine ⟨proper_update hsΩ (by simpa [unifList] using hcav.1) ?_, ?_⟩
      · intro w hvw
        by_cases hw : s.1 w = S.X w
        · rw [hw]
          exact hcav.2 w hvw
        · rcases hsd w hw with hw' | hw' | ⟨i, hi, -⟩
          · intro hc
            apply hcn
            refine Finset.mem_union_right _ ?_
            unfold earlierColors
            rw [Finset.mem_image]
            refine ⟨w, ?_, hc⟩
            rw [Finset.mem_filter, List.mem_toFinset]
            exact ⟨hw', hvw⟩
          · rw [show k - S.bList.length = 0 by omega, List.take_zero] at hw'
            simp at hw'
          · rw [tC_eq] at hi
            omega
      · intro w hw
        by_cases hwv : w = S.bList[k]
        · subst hwv
          exact Or.inl (getElem_mem_take _ _ _)
        · dsimp only [recolor] at hw
          rw [Function.update_of_ne hwv] at hw
          exact S.diff_mono (hsd w hw)
    by_cases h₂ : k - S.bList.length < S.sList.length
    · rw [dif_neg h₁, dif_pos h₂] at hst
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hst
      rw [Finset.mem_sdiff, Finset.mem_inter] at hc
      obtain ⟨⟨-, hcav⟩, -⟩ := hc
      unfold avail at hcav
      rw [Finset.mem_filter] at hcav
      refine ⟨proper_update hsΩ (by simpa [unifList] using hcav.1) hcav.2, ?_⟩
      intro w hw
      by_cases hwv : w = S.sList[k - S.bList.length]
      · subst hwv
        refine Or.inr (Or.inl ?_)
        rw [show k + 1 - S.bList.length = k - S.bList.length + 1 by omega]
        exact getElem_mem_take _ _ _
      · dsimp only [recolor] at hw
        rw [Function.update_of_ne hwv] at hw
        exact S.diff_mono (hsd w hw)
    by_cases h₃ : k - S.tC < S.m
    · rw [dif_neg h₁, dif_neg h₂, dif_pos h₃] at hst
      split_ifs at hst with h127
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hst
        unfold completions at hy
        rw [Finset.mem_filter] at hy
        refine ⟨hy.1, fun w hw => ?_⟩
        by_cases hwY : w ∈ S.Y ⟨k - S.tC, h₃⟩
        · refine Or.inr (Or.inr ⟨⟨k - S.tC, h₃⟩, ?_, hwY⟩)
          simp only
          rw [tC_eq] at h₃ ⊢
          omega
        · dsimp only at hw
          rw [hy.2.1 w hwY] at hw
          exact S.diff_mono (hsd w hw)
      · rw [Finset.mem_singleton] at hst
        subst hst
        exact ⟨hsΩ, fun w hw => S.diff_mono (hsd w hw)⟩
    · exfalso
      rw [tD_eq] at hk
      rw [tC_eq] at h₃
      omega

private lemma island_agree (hS : S.Valid) {k : ℕ} (h₃ : k - S.tC < S.m) (hk : S.tC ≤ k)
    {st : State W} (h : S.chain.Reach S.init k st) :
    st.1 ∈ Ω G (unifList q) ∧ ∀ w ∈ S.Y ⟨k - S.tC, h₃⟩, st.1 w = S.X w := by
  obtain ⟨hΩ, hd⟩ := S.inv_reach hS (by rw [tD_eq]; rw [tC_eq] at h₃ hk; omega) h
  refine ⟨hΩ, fun w hw => ?_⟩
  by_contra hne
  have hoff := hS.island_off ⟨k - S.tC, h₃⟩
  rcases hd w hne with h1 | h1 | ⟨j, hj, hwj⟩
  · refine Finset.disjoint_left.mp hoff hw ?_
    simp [List.mem_of_mem_take h1]
  · refine Finset.disjoint_left.mp hoff hw ?_
    simp [List.mem_of_mem_take h1]
  · have hji : j ≠ ⟨k - S.tC, h₃⟩ := by
      intro hji
      rw [hji] at hj
      simp only at hj
      omega
    have hdisj := P.disjoint (S.isl j) (S.isl ⟨k - S.tC, h₃⟩) (fun h => hji (hS.isl_inj h))
    exact Finset.disjoint_left.mp hdisj hwj hw

private lemma draw_case {A : ℕ} (hA : 0 < A) {O : Finset (State W)} (hcard : A ≤ 2 * O.card)
    {st st' : State W} {v : W} (hst : ∃ c, st' = (recolor st.1 v c, st.2)) :
    1 / (O.card : ℝ) ≤ factor G q A (.draw v (st.1 v)) * revKernel G q (.draw v (st.1 v)) st' st := by
  obtain ⟨c, rfl⟩ := hst
  simp only [factor, revKernel]
  rw [if_pos, mul_one]
  · exact one_div_le_two_div hA hcard
  · refine Prod.ext ?_ rfl
    simp only [recolor, Function.update_idem, Function.update_eq_self]

private lemma stay_case {A : ℕ} {k : ℕ} {st st' : State W} (hO : S.opts k st = {st})
    (ht : st' ∈ S.opts k st) :
    1 / ((S.opts k st).card : ℝ) ≤ factor G q A (.stay) * revKernel G q (.stay) st' st := by
  rw [hO, Finset.mem_singleton] at ht
  subst ht
  rw [hO]
  simp [factor, revKernel]

/-- Every step of the route chain at a reachable state is dominated by its
label's factor times its reverse kernel. -/
theorem kernel_le (hS : S.Valid) {A : ℕ} (hA : 0 < A) (hN : S.Numeric A)
    (hD : ∀ l ∈ S.chain.runs 0 S.tD S.init, S.DonorInputs (S.at' l S.tD).1)
    {k : ℕ} {st st' : State W} (hreach : S.chain.Reach S.init k st) (ht : st' ∈ S.chain.opts k st) :
    S.chain.kernel k st st' ≤ factor G q A (S.label k st st') * revKernel G q (S.label k st st') st' st := by
  have hkern : S.chain.kernel k st st' = 1 / ((S.opts k st).card : ℝ) := by
    unfold UChain.kernel
    rw [if_pos ht]
    rfl
  rw [hkern]
  have ht' : st' ∈ S.opts k st := ht
  obtain ⟨l, hl, hlst⟩ := id hreach
  have hat : S.at' l k = st := hlst
  by_cases h₁ : k < S.bList.length
  · have hlab : S.label k st st' = .draw S.bList[k] (st.1 S.bList[k]) := by
      unfold label
      rw [dif_pos h₁]
    have hcard := S.draw_card hS hN hl (Or.inl (by rw [tC_eq]; omega))
    rw [hat] at hcard
    rw [hlab]
    refine draw_case hA hcard ?_
    unfold opts at ht'
    rw [dif_pos h₁] at ht'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht'
    exact ⟨c, rfl⟩
  by_cases h₂ : k - S.bList.length < S.sList.length
  · have hlab : S.label k st st' =
        .draw S.sList[k - S.bList.length] (st.1 S.sList[k - S.bList.length]) := by
      unfold label
      rw [dif_neg h₁, dif_pos h₂]
    have hcard := S.draw_card hS hN hl (Or.inl (by rw [tC_eq]; omega))
    rw [hat] at hcard
    rw [hlab]
    refine draw_case hA hcard ?_
    unfold opts at ht'
    rw [dif_neg h₁, dif_pos h₂] at ht'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht'
    exact ⟨c, rfl⟩
  have hkC : S.tC ≤ k := by rw [tC_eq]; omega
  by_cases h₃ : k - S.tC < S.m
  · by_cases h127 : 127 < (S.zA ⟨k - S.tC, h₃⟩).card + (S.zB ⟨k - S.tC, h₃⟩).card
    · have hlab : S.label k st st' = .redraw S.a S.b (S.Y ⟨k - S.tC, h₃⟩) (S.zA ⟨k - S.tC, h₃⟩)
          (S.zB ⟨k - S.tC, h₃⟩) (S.RA ⟨k - S.tC, h₃⟩) (S.RB ⟨k - S.tC, h₃⟩) := by
        unfold label
        rw [dif_neg h₁, dif_neg h₂, dif_pos h₃, if_pos h127]
      have hO : S.opts k st = (completions G (unifList q) (S.Y ⟨k - S.tC, h₃⟩) S.a S.b st.1
          (S.RA ⟨k - S.tC, h₃⟩) (S.RB ⟨k - S.tC, h₃⟩)).image fun y => (y, st.2) := by
        unfold opts
        rw [dif_neg h₁, dif_neg h₂, dif_pos h₃, if_pos h127]
      rw [hlab]
      rw [hO] at ht' ⊢
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).1)]
      simp only [factor, revKernel]
      rw [if_pos trivial]
      obtain ⟨hΩ, hagree⟩ := S.island_agree hS h₃ hkC hreach
      have hdisj : Disjoint (S.zA ⟨k - S.tC, h₃⟩) (S.zB ⟨k - S.tC, h₃⟩) := by
        rw [Finset.disjoint_left]
        intro v hva hvb
        unfold zA at hva
        unfold zB at hvb
        rw [Finset.mem_filter] at hva hvb
        exact hS.ne (hva.2.symm.trans hvb.2)
      have hret := retained_card (G := islandGraph G (S.Y ⟨k - S.tC, h₃⟩)) hdisj
      have hsub : st.1 ∈ completions G (unifList q) (S.Y ⟨k - S.tC, h₃⟩) S.a S.b st.1
          (S.zA ⟨k - S.tC, h₃⟩) (S.zB ⟨k - S.tC, h₃⟩) := by
        unfold completions
        rw [Finset.mem_filter]
        refine ⟨hΩ, fun _ _ => rfl, ?_, ?_⟩
        · unfold zA
          exact Finset.filter_congr fun v hv => by rw [hagree v hv]
        · unfold zB
          exact Finset.filter_congr fun v hv => by rw [hagree v hv]
      have hRA : S.RA ⟨k - S.tC, h₃⟩ ⊆ S.zA ⟨k - S.tC, h₃⟩ := retainedA_subset _ _
      have hRB : S.RB ⟨k - S.tC, h₃⟩ ⊆ S.zB ⟨k - S.tC, h₃⟩ := retainedB_subset _ _
      have h127' : 127 ≤ (S.RA ⟨k - S.tC, h₃⟩).card + (S.RB ⟨k - S.tC, h₃⟩).card := by
        unfold RA RB
        rw [hret]
        omega
      have hdom := Reconstruction.compress_dominated hN.q1000 hN.deg (hN.dense ⟨k - S.tC, h₃⟩)
        hS.ne hRA hRB h127' hsub (y' := y)
      have hcomp : compress G (unifList q) (S.Y ⟨k - S.tC, h₃⟩) S.a S.b (S.RA ⟨k - S.tC, h₃⟩)
          (S.RB ⟨k - S.tC, h₃⟩) st.1 y = 1 / ((completions G (unifList q) (S.Y ⟨k - S.tC, h₃⟩)
            S.a S.b st.1 (S.RA ⟨k - S.tC, h₃⟩) (S.RB ⟨k - S.tC, h₃⟩)).card : ℝ) := by
        unfold compress redraw
        rw [if_pos hy]
      rw [hcomp] at hdom
      exact hdom
    · have hlab : S.label k st st' = .stay := by
        unfold label
        rw [dif_neg h₁, dif_neg h₂, dif_pos h₃, if_neg h127]
      have hO : S.opts k st = {st} := by
        unfold opts
        rw [dif_neg h₁, dif_neg h₂, dif_pos h₃, if_neg h127]
      rw [hlab]
      exact S.stay_case hO ht'
  have hkD : S.tD ≤ k := by rw [tD_eq]; rw [tC_eq] at h₃ hkC; omega
  by_cases hk : k = S.tD
  · have hlab : S.label k st st' = .vector st'.2 := by
      unfold label
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_pos hk]
    rw [hlab]
    subst hk
    rw [opts_tD] at ht' ⊢
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht'
    have hinj : Function.Injective fun v : Fin S.m' → ℕ × ℕ => (st.1, List.ofFn v) :=
      fun v₁ v₂ h => List.ofFn_injective (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj]
    have hz : S.DonorInputs st.1 := by
      rw [← hat]
      exact hD l hl
    have hnil : st.2 = [] := S.snd_nil le_rfl hreach
    simp only [factor, revKernel, List.length_ofFn]
    have hst : st = (st.1, []) := Prod.ext rfl hnil
    rw [if_pos hst, mul_one]
    exact S.vector_prob hS hz
  by_cases h₄ : k < S.tR
  · by_cases hp : (S.pending st.1 st.2).Nonempty
    · have hlab : S.label k st st' = .draw ((S.pending st.1 st.2).min' hp)
          (st.1 ((S.pending st.1 st.2).min' hp)) := by
        unfold label
        rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_pos h₄, dif_pos hp]
      have hcard := S.draw_card hS hN hl
        (Or.inr ⟨by unfold tH; omega, h₄, by rw [hat]; exact hp⟩)
      rw [hat] at hcard
      rw [hlab]
      refine draw_case hA hcard ?_
      unfold opts at ht'
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_pos h₄, dif_pos hp] at ht'
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht'
      exact ⟨c, rfl⟩
    · have hlab : S.label k st st' = .stay := by
        unfold label
        rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_pos h₄, dif_neg hp]
      have hO : S.opts k st = {st} := by
        unfold opts
        rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_pos h₄, dif_neg hp]
      rw [hlab]
      exact S.stay_case hO ht'
  by_cases h₅ : k - S.tR < S.m'
  · have hlab : S.label k st st' =
        .swap S.a S.b (S.DY ⟨k - S.tR, h₅⟩) (pairOf st.2 (k - S.tR)) := by
      unfold label
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_neg h₄, dif_pos h₅]
    have hO : S.opts k st = {(S.replace ⟨k - S.tR, h₅⟩ st.1 st.2, st.2)} := by
      unfold opts
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_neg h₄, dif_pos h₅]
    rw [hlab]
    rw [hO, Finset.mem_singleton] at ht'
    subst ht'
    rw [hO, Finset.card_singleton]
    have hreach' : S.chain.Reach S.init (S.tD + 1 + (k - S.tD - 1)) st := by
      rwa [show S.tD + 1 + (k - S.tD - 1) = k by omega]
    obtain ⟨hlen, hmem⟩ := S.snd_good _ hreach'
    have hlt : k - S.tR < st.2.length := by rw [hlen]; exact h₅
    have he : pairOf st.2 (k - S.tR) ∈ donorPairs q S.a S.b := by
      unfold pairOf
      rw [List.getD_eq_getElem _ _ hlt]
      exact hmem _ (List.getElem_mem _)
    unfold donorPairs at he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range, not_or] at he
    obtain ⟨⟨⟨-, h1a, h1b⟩, ⟨-, h2a, h2b⟩⟩, h12⟩ := he
    have heq : st = (fun w => if w ∈ S.DY ⟨k - S.tR, h₅⟩ then
        donorSwap S.a S.b (pairOf st.2 (k - S.tR))
          ((S.replace ⟨k - S.tR, h₅⟩ st.1 st.2, st.2).1 w)
        else (S.replace ⟨k - S.tR, h₅⟩ st.1 st.2, st.2).1 w,
        (S.replace ⟨k - S.tR, h₅⟩ st.1 st.2, st.2).2) := by
      refine Prod.ext ?_ rfl
      funext w
      simp only [replace]
      split_ifs with hw
      · exact (donorSwap_involutive hS.ne h1a h1b h2a h2b h12 _).symm
      · rfl
    simp only [factor, revKernel]
    rw [if_pos heq]
    norm_num
  · have hlab : S.label k st st' = .stay := by
      unfold label
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_neg h₄, dif_neg h₅]
    have hO : S.opts k st = {st} := by
      unfold opts
      rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg hk, if_neg h₄, dif_neg h₅]
    rw [hlab]
    exact S.stay_case hO ht'

end Setup

end Endpoint.External.RouteModel
