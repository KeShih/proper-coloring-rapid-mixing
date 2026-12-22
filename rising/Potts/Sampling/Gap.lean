import Potts.Sampling.Kernel
import Potts.Model.Gap
import Potts.Prob.Poincare

/-! # Reversibility and spectral gap of the ideal kernel

On the positive-weight states `supp`:

* the kernel never leaves `supp`, is reversible for `weight` (both from
  `kernel_apply` and the symmetry of the averaged energy) and is lazy;
* `poincare_of_gap` applies to `M = avgGen 1`: it is linear, local to
  `supp`, symmetric and positive semidefinite (`dirichlet_symm`,
  `dirichlet_nonneg`), its kernel is the constants, and `averaged_gap` gives
  the gap inequality with `a` whenever `a ≤ effSpare i + lam i` at every
  movable site;
* kernel of the energy: a function of zero energy is invariant under single
  tree flips of every instance of positive prior (`dirichlet_kernel`); every
  supported state reaches the all-blank state by blanking its public sites
  one at a time, each a singleton tree flip in the instance with all blanks
  enabled and the same hard edges (positive prior since every `lam v > 0`);
* hence `WGap supp weight kernel (a / (2 · 4^r))`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {lam : V → ℝ}
  {A : V → Finset ℕ} {p r : ℕ}

section Generator

theorem gen_add (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    (f g : (V → ℕ) → ℝ) (x : V → ℕ) : gen H L w (f + g) x = gen H L w f x + gen H L w g x := by
  unfold gen pairOp hat
  simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]

theorem gen_smul (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) : gen H L w (c • f) x = c * gen H L w f x := by
  unfold gen pairOp hat
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

/-- The generator of an instance only sees the cube through `x`. -/
theorem gen_congr (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    {f g : (V → ℕ) → ℝ} {x : V → ℕ}
    (h : ∀ a b : ℕ, ∀ T, T ⊆ trees H L x a b → f (flip x a b T) = g (flip x a b T)) :
    gen H L w f x = gen H L w g x := by
  unfold gen pairOp hat
  refine sum_congr rfl fun q _ => sum_congr rfl fun S _ => ?_
  congr 2
  exact sum_congr rfl fun T hT => by rw [h q.1 q.2 T (mem_powerset.mp hT)]

theorem avgGen_add (w : V → ℝ) (f g : (V → ℕ) → ℝ) (x : V → ℕ) :
    avgGen G β lam A p w (f + g) x = avgGen G β lam A p w f x + avgGen G β lam A p w g x := by
  unfold avgGen
  rw [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  split_ifs
  · rw [gen_add]; ring
  · simp

theorem avgGen_smul (w : V → ℝ) (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    avgGen G β lam A p w (c • f) x = c * avgGen G β lam A p w f x := by
  unfold avgGen
  rw [mul_sum]
  refine sum_congr rfl fun F _ => ?_
  split_ifs
  · rw [gen_smul]; ring
  · simp

theorem supp_subset : supp G β lam A p ⊆ states A p := filter_subset _ _

theorem inst_subset_states (F : Finset (Sym2 V) × Finset V) : inst A p F ⊆ states A p := by
  intro x hx
  rw [inst, mem_Ω_iff] at hx
  unfold states
  rw [Fintype.mem_piFinset]
  exact fun v => flagList_subset_fullList F.2 v (hx.1 v)

theorem mem_supp_of_inst (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) {F : Finset (Sym2 V) × Finset V}
    (hF : F ∈ flags G) (hpF : 0 < prior G β lam F) {x : V → ℕ} (hx : x ∈ inst A p F) :
    x ∈ supp G β lam A p := by
  refine mem_filter.mpr ⟨inst_subset_states F hx, ?_⟩
  have h := single_le_sum (f := fun F' => prior G β lam F' * (if x ∈ inst A p F' then 1 else 0))
    (fun F' _ => mul_nonneg (prior_nonneg G β lam hβ hlam F') (by split_ifs <;> norm_num)) hF
  simp only [if_pos hx, mul_one] at h
  unfold weight
  linarith

/-- The averaged generator at a supported state only sees supported states. -/
theorem avgGen_local (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (w : V → ℝ) {f g : (V → ℕ) → ℝ}
    (hfg : ∀ x ∈ supp G β lam A p, f x = g x) (x : V → ℕ) :
    avgGen G β lam A p w f x = avgGen G β lam A p w g x := by
  unfold avgGen
  refine sum_congr rfl fun F hF => ?_
  split_ifs with hx
  · rcases (prior_nonneg G β lam hβ hlam F).lt_or_eq with hp | hp
    · congr 1
      refine gen_congr _ _ w fun a b T hT => hfg _ ?_
      exact mem_supp_of_inst hβ hlam hF hp (flip_mem hx hT)
    · rw [← hp, zero_mul, zero_mul]
  · rfl

/-- Sums against the generator over `states` and over `supp` agree. -/
theorem sum_states_eq_sum_supp (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (w : V → ℝ) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ states A p, g x * avgGen G β lam A p w f x =
      ∑ x ∈ supp G β lam A p, g x * avgGen G β lam A p w f x := by
  unfold supp
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · have h0 : weight G β lam A p x = 0 :=
      le_antisymm (not_lt.mp h) (weight_nonneg G β lam A p hβ hlam x)
    rw [avgGen_eq_zero_of_weight G β lam A p hβ hlam w f h0, mul_zero]

theorem mono_blank : mono G (blank p : V → ℕ) = ∅ := by
  unfold mono
  rw [filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hadj : G.Adj u v := by simpa using he
    have hne : u ≠ v := hadj.ne
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    intro h
    exact hne (blank_injective p h)

omit [DecidableEq V] in
theorem blanks_blank : blanks p (blank p : V → ℕ) = univ := by
  unfold blanks
  simp

theorem blank_mem_states : (blank p : V → ℕ) ∈ states A p := by
  unfold states fullList
  rw [Fintype.mem_piFinset]
  exact fun v => mem_insert_self _ _

/-- The all-blank state has weight `∏ lam v`. -/
theorem weight_allBlank (hA : ∀ v, A v ⊆ range p) :
    weight G β lam A p (blank p) = ∏ v, lam v := by
  rw [weight_eq_potts G β lam A p hA]
  simp [potts, blank_mem_states, blanks_blank, mono_blank]

/-- The all-blank state has positive weight. -/
theorem blank_mem_supp (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) : (blank p : V → ℕ) ∈ supp G β lam A p := by
  refine mem_filter.mpr ⟨blank_mem_states, ?_⟩
  rw [weight_allBlank hA]
  exact prod_pos fun v _ => (hlam v).1

/-- A supported state lies in an instance of positive prior. -/
theorem exists_inst_of_mem_supp (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) {x : V → ℕ} (hx : x ∈ supp G β lam A p) :
    ∃ F ∈ flags G, 0 < prior G β lam F ∧ x ∈ inst A p F := by
  by_contra hne
  push Not at hne
  have hW := (mem_filter.mp hx).2
  have h0 : weight G β lam A p x = 0 := by
    unfold weight
    refine sum_eq_zero fun F hF => ?_
    by_cases hxF : x ∈ inst A p F
    · rw [if_pos hxF, mul_one]
      exact le_antisymm (not_lt.mp fun h => hne F hF h hxF) (prior_nonneg G β lam hβ hlam F)
    · rw [if_neg hxF, mul_zero]
  linarith

/-- Enabling every blank keeps a positive prior when every `lam v > 0`. -/
theorem prior_univ_pos (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) {F : Finset (Sym2 V) × Finset V}
    (hpF : 0 < prior G β lam F) : 0 < prior G β lam (F.1, univ) := by
  unfold prior at hpF ⊢
  have hE : 0 ≤ ∏ e ∈ G.edgeFinset, (if e ∈ F.1 then 1 - β e else β e) :=
    prod_nonneg fun e he => by
      have := hβ e he
      split_ifs <;> linarith
  have hS : 0 ≤ ∏ v, (if v ∈ F.2 then lam v else 1 - lam v) :=
    prod_nonneg fun v _ => by
      have := hlam v
      split_ifs <;> linarith
  have hE' : 0 < ∏ e ∈ G.edgeFinset, (if e ∈ F.1 then 1 - β e else β e) := by
    rcases hE.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpF
      exact absurd hpF (lt_irrefl 0)
  refine mul_pos hE' (prod_pos fun v _ => ?_)
  simp only [mem_univ, if_true]
  exact (hlam v).1

/-- In the instance with all blanks enabled, a public site is an active singleton tree
for the pair (its label, its blank). -/
theorem singleton_mem_trees (hA : ∀ v, A v ⊆ range p) {S : Finset (Sym2 V)} {x : V → ℕ}
    (hx : x ∈ Ω (hard S) (flagList A p univ)) {i : V} (hi : x i ≠ blank p i) :
    {i} ∈ trees (hard S) (flagList A p univ) x (x i) (blank p i) := by
  have hfull : ∀ v, flagList A p univ v = fullList A p v := fun v => by simp [flagList]
  rw [mem_Ω_iff] at hx
  obtain ⟨hl, hn⟩ := hx
  rw [Endpoint.Pinning.Cube.mem_trees]
  refine ⟨subset_univ _, ?_, ?_, ?_⟩
  · rw [coe_singleton]
    exact SimpleGraph.IsTree.of_subsingleton
  · intro j hj
    rw [mem_singleton] at hj
    subst hj
    refine ⟨Or.inl rfl, hl j, ?_⟩
    rw [hfull]
    exact mem_insert_self _ _
  · intro j hj k hjk hk
    rw [mem_singleton] at hj
    subst hj
    rcases hk with hk | hk
    · exact absurd hk.symm (hn j k hjk)
    · have hkl := hl k
      rw [hfull, fullList, mem_insert] at hkl
      rcases hkl with h | h
      · rw [mem_singleton]
        exact blank_injective p (h.symm.trans hk)
      · rw [hk] at h
        exact absurd h (blank_notMem A p hA j k)

/-- A function invariant under single tree flips of all instances of positive prior
is constant on `supp`. -/
theorem eq_blank_of_flip_invariant (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1)
    {f : (V → ℕ) → ℝ}
    (hf : ∀ F ∈ flags G, 0 < prior G β lam F → ∀ x ∈ inst A p F, ∀ a b : ℕ,
      ∀ D ∈ trees (hard F.1) (flagList A p F.2) x a b, f (flip x a b {D}) = f x)
    {x : V → ℕ} (hx : x ∈ supp G β lam A p) : f x = f (blank p) := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  suffices H : ∀ n : ℕ, ∀ x ∈ supp G β lam A p,
      (univ.filter fun i => x i ≠ blank p i).card = n → f x = f (blank p) from H _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro x _ hn
    have hxb : x = blank p := by
      funext i
      by_contra h
      have : i ∈ univ.filter fun i => x i ≠ blank p i := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [card_eq_zero.mp hn] at this
      exact absurd this (notMem_empty i)
    rw [hxb]
  | succ n ih =>
    intro x hx hn
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => x i ≠ blank p i).card)
    have hi' : x i ≠ blank p i := (mem_filter.mp hi).2
    obtain ⟨F₀, hF₀, hp₀, hx₀⟩ := exists_inst_of_mem_supp hβ hlam' hx
    set F : Finset (Sym2 V) × Finset V := (F₀.1, univ) with hFdef
    have hF : F ∈ flags G := by
      simp only [flags, mem_product, mem_univ, and_true] at hF₀ ⊢
      exact hF₀
    have hpF : 0 < prior G β lam F := prior_univ_pos hβ hlam hp₀
    have hxF : x ∈ inst A p F := by
      rw [inst, mem_Ω_iff] at hx₀ ⊢
      refine ⟨fun v => ?_, hx₀.2⟩
      have := flagList_subset_fullList F₀.2 v (hx₀.1 v)
      simpa [hFdef, flagList] using this
    have hD := singleton_mem_trees hA hxF hi'
    have hflip := hf F hF hpF x hxF (x i) (blank p i) {i} hD
    set y := flip x (x i) (blank p i) {{i}} with hy
    have hyF : y ∈ inst A p F := flip_mem hxF (singleton_subset_iff.mpr hD)
    have hys : y ∈ supp G β lam A p := mem_supp_of_inst hβ hlam' hF hpF hyF
    have hyv : ∀ j, y j = if j = i then blank p i else x j := by
      intro j
      rw [hy]
      unfold flip
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have hcard : (univ.filter fun j => y j ≠ blank p j).card = n := by
      have hset : (univ.filter fun j => y j ≠ blank p j) =
          (univ.filter fun j => x j ≠ blank p j).erase i := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_erase, hyv]
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [hset, card_erase_of_mem hi, hn]
      rfl
    rw [← hflip]
    exact ih y hys hcard

/-- Poincaré inequality for the averaged generator on `supp` at unit masses. -/
theorem poincare_supp (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) {a : ℝ} (ha : 0 < a)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i) (f : (V → ℕ) → ℝ) :
    a * (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x ^ 2 -
        (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x) ^ 2 /
          ∑ x ∈ supp G β lam A p, weight G β lam A p x) ≤
      2 * ∑ x ∈ supp G β lam A p, f x * avgGen G β lam A p (fun _ => 1) f x := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  have hw : ∀ i : V, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hdir : ∀ g : (V → ℕ) → ℝ, dirichlet G β lam A p (fun _ => 1) g =
      ∑ x ∈ supp G β lam A p, g x * avgGen G β lam A p (fun _ => 1) g x :=
    fun g => sum_states_eq_sum_supp hβ hlam' _ g g
  refine poincare_of_gap (supp G β lam A p) (weight G β lam A p)
    (fun x hx => (mem_filter.mp hx).2) (avgGen G β lam A p (fun _ => 1))
    (fun f g x => avgGen_add _ f g x) (fun c f x => avgGen_smul _ c f x)
    (fun f g hfg x _ => avgGen_local hβ hlam' _ hfg x) ?_ ?_ ?_ ha ?_ f
  · intro f g
    rw [← sum_states_eq_sum_supp hβ hlam', ← sum_states_eq_sum_supp hβ hlam',
      dirichlet_symm G β lam A p hA]
  · intro g
    rw [← hdir]
    exact dirichlet_nonneg G β lam A p hA hβ hlam' hw g
  · intro g hg
    rw [← hdir] at hg
    refine ⟨g (blank p), fun x hx => eq_blank_of_flip_invariant hA hβ hlam ?_ hx⟩
    intro F hF hpF y hy a b D hD
    exact dirichlet_kernel G β lam A p hA hβ hlam' hw hg hF hpF hy hD
  · intro g
    have h := averaged_gap G β lam A p hA hβ hlam' hw ha.le
      (fun i hi => by simpa using hs i hi) g
    rw [hdir] at h
    refine h.trans_eq ?_
    congr 1
    unfold genNormSq supp
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · have h0 : weight G β lam A p x = 0 :=
        le_antisymm (not_lt.mp hx) (weight_nonneg G β lam A p hβ hlam' x)
      rw [avgGen_eq_zero_of_weight G β lam A p hβ hlam' _ g h0]
      simp

end Generator

section Chain

/-- Indicator of a state. -/
private def delta (y : V → ℕ) : (V → ℕ) → ℝ := fun z => if z = y then 1 else 0

/-- Entries of the ideal kernel from the generator. -/
theorem kernel_eval (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    {x y : V → ℕ} (hx : x ∈ supp G β lam A p) (hy : y ∈ states A p) :
    kernel G β lam A p r x y = (if x = y then 1 else 0) -
      avgGen G β lam A p (fun _ => 1) (fun z => if z = y then 1 else 0) x /
        (4 ^ r * weight G β lam A p x) := by
  have h := kernel_apply hA hβ hlam hr hx (fun z => if z = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos hy] at h
  exact h

/-- The averaged generator is symmetric on indicators. -/
theorem avgGen_delta_symm (hA : ∀ v, A v ⊆ range p) {x y : V → ℕ} (hx : x ∈ states A p)
    (hy : y ∈ states A p) :
    avgGen G β lam A p (fun _ => 1) (fun z => if z = y then 1 else 0) x =
      avgGen G β lam A p (fun _ => 1) (fun z => if z = x then 1 else 0) y := by
  have h := dirichlet_symm G β lam A p hA (fun _ => 1) (fun z => if z = y then (1 : ℝ) else 0)
    (fun z => if z = x then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos hx, if_pos hy] at h
  exact h

variable (G β lam A p r)

theorem kernel_eq_zero (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    {x y : V → ℕ} (hx : x ∈ supp G β lam A p) (hy : y ∈ states A p)
    (hy' : y ∉ supp G β lam A p) : kernel G β lam A p r x y = 0 := by
  rw [kernel_eval hA hβ hlam hr hx hy]
  have hxy : x ≠ y := fun h => hy' (h ▸ hx)
  have h0 : avgGen G β lam A p (fun _ => 1) (fun z => if z = y then 1 else 0) x =
      avgGen G β lam A p (fun _ => 1) ((0 : ℝ) • fun z => if z = y then 1 else 0) x := by
    refine avgGen_local hβ hlam _ (fun z hz => ?_) x
    have hzy : z ≠ y := fun h => hy' (h ▸ hz)
    simp [hzy]
  rw [h0, avgGen_smul, if_neg hxy]
  simp

theorem kernel_lazy (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r) :
    Lazy (supp G β lam A p) (weight G β lam A p) (kernel G β lam A p r) := by
  have hst := kernel_stoch G β lam A p r hβ hlam
  refine ⟨fun x hx => (mem_filter.mp hx).2, fun x hx y hy => (hst x (supp_subset hx)).1 y
    (supp_subset hy), fun x hx => ?_, fun x hx y hy => ?_, fun x _ => ?_⟩
  · rw [← (hst x (supp_subset hx)).2]
    refine sum_subset supp_subset fun y hy hy' => ?_
    exact kernel_eq_zero G β lam A p r hA hβ hlam hr hx hy hy'
  · have hW := (mem_filter.mp hx).2
    have hW' := (mem_filter.mp hy).2
    rw [kernel_eval hA hβ hlam hr hx (supp_subset hy), kernel_eval hA hβ hlam hr hy
      (supp_subset hx), avgGen_delta_symm hA (supp_subset hx) (supp_subset hy)]
    by_cases hxy : x = y
    · subst hxy
      rfl
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      field_simp
      ring
  · exact half_le_kernelWith A p r (edgeProb_mem hβ) (siteProb_mem p hlam)
      (fun _ hk => thr_nonneg (mem_Icc.mp hk).1) x

/-- Spectral gap of the ideal kernel. -/
theorem kernel_gap (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r) {a : ℝ}
    (ha : 0 < a) (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i) :
    WGap (supp G β lam A p) (weight G β lam A p) (kernel G β lam A p r) (a / (2 * 4 ^ r)) := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  intro f
  have hP := poincare_supp hA hβ hlam ha hs f
  have hstep : ∀ x ∈ supp G β lam A p, weight G β lam A p x * f x *
      (f x - markovApply (supp G β lam A p) (kernel G β lam A p r) f x) =
        f x * avgGen G β lam A p (fun _ => 1) f x / 4 ^ r := by
    intro x hx
    have hW := (mem_filter.mp hx).2
    have happ : markovApply (supp G β lam A p) (kernel G β lam A p r) f x =
        ∑ y ∈ states A p, kernel G β lam A p r x y * f y := by
      unfold markovApply
      refine sum_subset supp_subset fun y hy hy' => ?_
      rw [kernel_eq_zero G β lam A p r hA hβ hlam' hr hx hy hy', zero_mul]
    rw [happ, kernel_apply hA hβ hlam' hr hx f]
    field_simp
    ring
  rw [sum_congr rfl hstep, ← sum_div]
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  rw [le_div_iff₀ h4]
  calc a / (2 * 4 ^ r) * (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x ^ 2 -
        (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x) ^ 2 /
          ∑ x ∈ supp G β lam A p, weight G β lam A p x) * 4 ^ r =
      a * (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x ^ 2 -
        (∑ x ∈ supp G β lam A p, weight G β lam A p x * f x) ^ 2 /
          ∑ x ∈ supp G β lam A p, weight G β lam A p x) / 2 := by
        field_simp
    _ ≤ _ := by linarith

end Chain

end

end Potts.Sampling
