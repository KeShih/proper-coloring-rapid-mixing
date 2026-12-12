import ColoringFiveQuarters.Consequences
import Endpoint.Potential

/-!
# From hereditary spectral independence to a physical gap

Pinning means restricting the original space of proper colorings to a fiber.
The conditional law remains uniform and the single-site projections at all
remaining vertices are unchanged. The only probabilistic hypothesis in the
induction is the weighted one-coordinate variance inequality on each fiber.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

section Fiber

variable {α β : Type*} [DecidableEq β]

/-- Uniform conditional expectation given the value of a finite observable. -/
noncomputable def given (T : Finset α) (X : α → β) (f : α → ℝ) (x : α) : ℝ :=
  finE (T.filter fun y => X y = X x) f

lemma finE_given (T : Finset α) (X : α → β) (f : α → ℝ) :
    finE T (given T X f) = finE T f := by
  have hm : ∀ x ∈ T, X x ∈ T.image X := fun _ hx => mem_image_of_mem X hx
  unfold finE
  congr 1
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun b hb => ?_
  let S := T.filter fun y => X y = b
  have hS : S.Nonempty := by
    obtain ⟨x, hx, hxb⟩ := mem_image.mp hb
    exact ⟨x, mem_filter.mpr ⟨hx, hxb⟩⟩
  have h : ∀ x ∈ S, given T X f x = finE S f := by
    intro x hx
    unfold given
    rw [(mem_filter.mp hx).2]
  change ∑ x ∈ S, given T X f x = ∑ x ∈ S, f x
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, finE,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')]

/-- Total variance on the exact fibers of an observable. -/
lemma total_variance {T : Finset α} (hT : T.Nonempty) (X : α → β) (f : α → ℝ) :
    finVar T f - finVar T (given T X f) =
      finE T (fun x => finVar (T.filter fun y => X y = X x) f) := by
  have h : ∀ x ∈ T, finVar (T.filter fun y => X y = X x) f =
      given T X (fun y => f y * f y) x - given T X f x * given T X f x := by
    intro x hx
    rw [finVar_eq_sub_sq (T.filter fun y => X y = X x)
      ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩, sq]
    rfl
  rw [finE_congr T h, finE_sub, finE_given, finVar_eq_sub_sq _ hT,
    finVar_eq_sub_sq _ hT, finE_given]
  unfold finNormSq finInner
  ring

end Fiber

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Proper colorings with all coordinates outside the live set fixed. -/
def pinned (s : Finset V) (σ : V → C) : Finset (V → C) :=
  (Ω G L).filter fun τ => ∀ v ∉ s, τ v = σ v

/-- The graph-weighted version of the dual SI inequality at every feasible pinning. -/
def HereditarySI : Prop :=
  ∀ (s : Finset V) (σ : V → C), σ ∈ Ω G L → ∀ f : (V → C) → ℝ,
    ∑ i ∈ s, rate G s i * finVar (pinned G L s σ)
      (given (pinned G L s σ) (fun τ => τ i) f) ≤ finVar (pinned G L s σ) f

variable {G L}

lemma pinned_nonempty {σ : V → C} (hσ : σ ∈ Ω G L) (s : Finset V) :
    (pinned G L s σ).Nonempty :=
  ⟨σ, mem_filter.mpr ⟨hσ, fun _ _ => rfl⟩⟩

lemma pinned_erase {σ τ : V → C} {s : Finset V} (hτ : τ ∈ pinned G L s σ) (i : V) :
    pinned G L (s.erase i) τ = (pinned G L s σ).filter (fun ρ => ρ i = τ i) := by
  have h := (mem_filter.mp hτ).2
  ext ρ
  simp only [pinned, mem_filter]
  constructor
  · rintro ⟨hρ, he⟩
    refine ⟨⟨hρ, fun v hv => ?_⟩, he i (notMem_erase _ _)⟩
    exact (he v (fun hv' => hv (mem_erase.mp hv').2)).trans (h v hv)
  · rintro ⟨⟨hρ, he⟩, hi⟩
    refine ⟨hρ, fun v hv => ?_⟩
    by_cases hvi : v = i
    · exact hvi.symm ▸ hi
    · have hvs : v ∉ s := fun hvs => hv (mem_erase.mpr ⟨hvi, hvs⟩)
      exact (he v hvs).trans (h v hvs).symm

/-- At one live vertex, resampling uniformly from its available colors samples
the whole pinned space uniformly. -/
lemma Pv_singleton {σ τ : V → C} {i : V} (hτ : τ ∈ pinned G L {i} σ)
    (f : (V → C) → ℝ) : Pv G L i f τ = finE (pinned G L {i} σ) f := by
  obtain ⟨hτΩ, hτfix⟩ := mem_filter.mp hτ
  have him : (avail G L τ i).image (recolor τ i) = pinned G L {i} σ := by
    ext ρ
    rw [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine mem_filter.mpr ⟨recolor_mem_Ω hτΩ hc, fun v hv => ?_⟩
      rw [recolor, Function.update_of_ne (show v ≠ i by simpa using hv)]
      exact hτfix v hv
    · intro hρ
      obtain ⟨hρΩ, hρfix⟩ := mem_filter.mp hρ
      have heq : recolor τ i (ρ i) = ρ := by
        ext v
        by_cases hv : v = i
        · simp [recolor, hv]
        · have hn : v ∉ ({i} : Finset V) := by simpa using hv
          rw [recolor, Function.update_of_ne hv, hτfix v hn, hρfix v hn]
      refine ⟨ρ i, ?_, heq⟩
      rw [← avail_recolor_same τ i (ρ i), heq]
      exact self_mem_avail hρΩ i
  have hinj : Set.InjOn (recolor τ i) (avail G L τ i) := by
    intro a _ b _ hab
    simpa [recolor] using congrFun hab i
  unfold Pv availCard finE
  rw [← him, sum_image hinj, card_image_of_injOn hinj]

lemma variance_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (i : V) (f : (V → C) → ℝ) :
    finVar (pinned G L {i} σ) f = finNormSq (pinned G L {i} σ) (Qv G L i f) := by
  unfold finVar finNormSq
  have h : ∀ τ ∈ pinned G L {i} σ,
      f τ - finE (pinned G L {i} σ) f = Qv G L i f τ :=
    fun τ hτ => by rw [Qv, Pv_singleton hτ]
  exact finInner_congr _ h h

omit [Fintype V] [DecidableEq V] in
lemma rate_pos (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) :
    0 < rate G s i := by unfold rate; positivity

omit [Fintype V] in
lemma one_lt_sum_rate (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (h : 1 < s.card) : 1 < ∑ i ∈ s, rate G s i := by
  have hn : (1 : ℝ) < s.card := by exact_mod_cast h
  calc
    (1 : ℝ) < ∑ _ ∈ s, 2 / ((s.card : ℝ) + 1) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
      linarith
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have hsub : s.filter (G.Adj i) ⊆ s.erase i :=
        fun v hv => mem_erase.mpr ⟨(G.ne_of_adj (mem_filter.mp hv).2).symm,
          (mem_filter.mp hv).1⟩
      have hd : liveDeg G s i + 1 ≤ s.card := by
        have hc := card_le_card hsub
        rw [card_erase_of_mem hi] at hc
        unfold liveDeg
        omega
      have hd' : (liveDeg G s i : ℝ) + 1 ≤ s.card := by exact_mod_cast hd
      unfold rate
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- Coefficient form of the deterministic deletion inequality (5). -/
def DeletionBound (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V → V → ℝ) : Prop :=
  (∀ j : V, 1 ≤ F {j} j) ∧
  ∀ s : Finset V, 1 < s.card → ∀ j ∈ s,
    ∑ i ∈ s.erase j, rate G s i * F (s.erase i) j ≤
      ((∑ i ∈ s, rate G s i) - 1) * F s j

omit [Fintype V] in
lemma pot_deletionBound (G : SimpleGraph V) [DecidableRel G.Adj] :
    DeletionBound G (fun s _ => pot G s) := by
  constructor
  · intro j
    simp only [pot, sum_singleton]
    exact one_le_pow₀ (by norm_num)
  · intro s _ j _
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset j s) ?_) (pot_step G s)
    intro i _ _
    exact mul_nonneg (rate_pos G s i).le (sum_nonneg fun _ _ => by positivity)

omit [Fintype V] [DecidableEq V] in
private lemma avg_sum {α : Type*} (T : Finset α) (s : Finset V) (f : V → α → ℝ) :
    finE T (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, finE T (f j) := by
  unfold finE
  rw [sum_comm, sum_div]

/-- Averaging a Poincaré inequality after fixing coordinate `i` retains exactly
the original heat-bath energies for all remaining live sites. -/
lemma average_pinned {s : Finset V} {σ : V → C} (hσ : σ ∈ Ω G L)
    (i : V) (f : (V → C) → ℝ) (a : V → ℝ)
    (h : ∀ τ ∈ Ω G L, finVar (pinned G L (s.erase i) τ) f ≤
      ∑ j ∈ s.erase i, a j * finNormSq (pinned G L (s.erase i) τ) (Qv G L j f)) :
    finVar (pinned G L s σ) f -
      finVar (pinned G L s σ) (given (pinned G L s σ) (fun τ => τ i) f) ≤
      ∑ j ∈ s.erase i, a j * finNormSq (pinned G L s σ) (Qv G L j f) := by
  let T := pinned G L s σ
  let X := fun τ : V → C => τ i
  let E := fun (j : V) (τ : V → C) => Qv G L j f τ * Qv G L j f τ
  rw [total_variance (pinned_nonempty hσ s)]
  calc
    _ ≤ finE T (fun τ => ∑ j ∈ s.erase i, a j * given T X (E j) τ) := by
      refine finE_mono _ fun τ hτ => ?_
      have hτ' := h τ (mem_filter.mp hτ).1
      rw [pinned_erase hτ] at hτ'
      exact hτ'
    _ = _ := by
      rw [avg_sum T _ (fun j τ => a j * given T X (E j) τ)]
      refine sum_congr rfl fun j _ => ?_
      rw [finE_smul, finE_given]
      rfl

omit [Fintype V] in
private lemma sum_erase_comm (s : Finset V) (g : V → V → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = ∑ j ∈ s, ∑ i ∈ s.erase j, g i j := by
  have he : ∀ i, s.erase i = s.filter (fun j => j ≠ i) := by
    intro i
    ext j
    simp [and_comm]
  simp_rw [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [ne_comm]

omit [Fintype V] in
private lemma combine_bounds {F : Finset V → V → ℝ} (hF : DeletionBound G F)
    {s : Finset V} (hs : 1 < s.card) (v : ℝ) (p e : V → ℝ)
    (he : ∀ j : V, 0 ≤ e j) (hp : ∑ i ∈ s, rate G s i * p i ≤ v)
    (hi : ∀ i ∈ s, v - p i ≤ ∑ j ∈ s.erase i, F (s.erase i) j * e j) :
    v ≤ ∑ j ∈ s, F s j * e j := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (one_lt_sum_rate G hs))
  calc
    _ ≤ ∑ i ∈ s, rate G s i * (v - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left hp _
    _ ≤ ∑ i ∈ s, rate G s i * ∑ j ∈ s.erase i, F (s.erase i) j * e j :=
      sum_le_sum fun i his => mul_le_mul_of_nonneg_left (hi i his) (rate_pos G s i).le
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, rate G s i * F (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      exact sum_erase_comm s (fun i j => rate G s i * F (s.erase i) j * e j)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF.2 s hs j hj) (he j)

/-- Weighted physical induction (6), valid on every feasible fiber. -/
theorem weighted_variance_of_hereditarySI (hSI : HereditarySI G L)
    {F : Finset V → V → ℝ} (hF : DeletionBound G F)
    (s : Finset V) {σ : V → C} (hσ : σ ∈ Ω G L) (f : (V → C) → ℝ) :
    finVar (pinned G L s σ) f ≤
      ∑ j ∈ s, F s j * finNormSq (pinned G L s σ) (Qv G L j f) := by
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with hs | hs | hs
    · obtain rfl : s = ∅ := card_eq_zero.mp (by omega)
      have h : pinned G L ∅ σ = {σ} := by
        ext τ
        rw [pinned, mem_filter, mem_singleton]
        exact ⟨fun h => funext fun v => h.2 v (notMem_empty _),
          by rintro rfl; exact ⟨hσ, fun _ _ => rfl⟩⟩
      simp [h, finVar, finNormSq, finInner, finE]
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hs
      rw [sum_singleton, variance_singleton]
      exact le_mul_of_one_le_left (finNormSq_nonneg _ _) (hF.1 j)
    · apply combine_bounds hF hs _
        (fun i => finVar (pinned G L s σ) (given (pinned G L s σ) (fun τ => τ i) f))
        (fun j => finNormSq (pinned G L s σ) (Qv G L j f))
        (fun _ => finNormSq_nonneg _ _) (hSI s σ hσ f)
      intro i hi
      exact average_pinned hσ i f (F (s.erase i))
        (fun _ hτ => ih (s.erase i) (erase_ssubset hi) hτ)

/-- The global degree potential yields the unnormalized relaxation bound on
the original physical dynamics. -/
theorem variance_of_hereditarySI (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    (hSI : HereditarySI G L) (f : (V → C) → ℝ) :
    finVar (Ω G L) f ≤ (∑ i : V, (2 : ℝ) ^ G.degree i) *
      finInner (Ω G L) f (Lop G L f) := by
  obtain ⟨σ, hσ⟩ := Ω_nonempty hL
  have h := weighted_variance_of_hereditarySI hSI (pot_deletionBound G) univ hσ f
  have hp : pinned G L univ σ = Ω G L := by simp [pinned]
  have hpot : pot G univ = ∑ i : V, (2 : ℝ) ^ G.degree i := by
    refine sum_congr rfl fun i _ => ?_
    have hd : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [liveDeg, hd, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hp, ← mul_sum, hpot, ← finInner_Lop_eq_sum_normSq] at h
  exact h

/-- A unit-rate spectral gap of `1 / (n * 2^Δ)` under hereditary SI. -/
theorem gap_of_hereditarySI [Nonempty V] (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    (hSI : HereditarySI G L) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    HasUnitRateGap G L (1 / ((Fintype.card V : ℝ) * 2 ^ Δ)) := by
  intro f
  have hb : (∑ i : V, (2 : ℝ) ^ G.degree i) ≤ (Fintype.card V : ℝ) * 2 ^ Δ := by
    calc
      _ ≤ ∑ _i : V, (2 : ℝ) ^ Δ :=
        sum_le_sum fun i _ => pow_le_pow_right₀ (by norm_num) (hΔ i)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have he : 0 ≤ finInner (Ω G L) f (Lop G L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact (variance_of_hereditarySI hL hSI f).trans (mul_le_mul_of_nonneg_right hb he)

end Endpoint.Pinning
