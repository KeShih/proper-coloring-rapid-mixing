import Targets.Mixing
import Rising

/-! Representation change between the finite chains of the targets and the
archived chains on functions V → ℕ. The archived state space is the support of
the weight, so columns of zero weight have to be checked separately. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Transport

open ColoringFiveQuarters (markovPow markovPow_succ_right)

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {n q : ℕ} {G : Graph n} {β η : ℝ} (e : V ≃ Fin n)

/-- A coloring read along the relabeling. -/
def lift (x : Coloring n q) : V → ℕ := fun v => (x (e v)).val

omit [Fintype V] [DecidableEq V] in
theorem lift_inj : Function.Injective (lift (q := q) e) := by
  intro x y h
  funext i
  have := congrFun h (e.symm i)
  simpa [lift, Fin.ext_iff] using this

theorem lift_surj {z : V → ℕ} (hz : z ∈ Thermal.space V q) :
    ∃ x : Coloring n q, lift e x = z := by
  rw [Thermal.in_space] at hz
  refine ⟨fun i => ⟨z (e.symm i), Finset.mem_range.mp (hz _)⟩, ?_⟩
  funext v
  simp [lift]

theorem lift_space (x : Coloring n q) : lift e x ∈ Thermal.space V q :=
  Thermal.in_space.mpr fun v => Finset.mem_range.mpr (x (e v)).isLt

theorem mono_card (hG : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v)) (x : Coloring n q) :
    (Potts.mono H (lift e x)).card = mono G x := by
  symm
  unfold mono
  refine Finset.card_bij (fun p _ => s(e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Potts.Counting.mem_mono_mk, hG]
    simpa [lift] using ⟨hp.1.2, congrArg Fin.val hp.2⟩
  · intro a ha b hb hab
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [Sym2.eq_iff] at hab
    simp only [EmbeddingLike.apply_eq_iff_eq] at hab
    rcases hab with h | h
    · exact Prod.ext h.1 h.2
    · have h1 := ha.1.1
      rw [h.1, h.2] at h1
      exact absurd h1 (lt_asymm hb.1.1)
  · intro s hs
    induction s using Sym2.inductionOn with
    | hf u v =>
      rw [Potts.Counting.mem_mono_mk, hG] at hs
      obtain ⟨h1, h2⟩ := hs
      have h2' : x (e u) = x (e v) := Fin.ext h2
      rcases lt_or_gt_of_ne h1.ne with h | h
      · exact ⟨(e u, e v), by simp [edges, h, h1, h2'], by simp⟩
      · exact ⟨(e v, e u), by simp [edges, h, h1.symm, h2'], by simp [Sym2.eq_swap]⟩

variable (hG : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v))
include hG

theorem weight_eq (β : ℝ) (x : Coloring n q) :
    Thermal.weight H β (lift e x) = pottsWeight G q β x := by
  unfold Thermal.weight pottsWeight
  rw [mono_card e hG]

theorem mem_states (hβ : 0 ≤ β) (x : Coloring n q) :
    lift e x ∈ Thermal.states H q β ↔ 0 < pottsWeight G q β x := by
  rcases hβ.eq_or_lt with rfl | hb
  · constructor
    · intro h
      rw [← weight_eq e hG, Rising.Low.on_support h]
      norm_num
    · intro h
      by_contra hc
      rw [← weight_eq e hG, Rising.Low.illegal_zero (lift_space e x) hc] at h
      exact lt_irrefl _ h
  · rw [Thermal.states_positive hb]
    exact iff_of_true (lift_space e x) (pow_pos hb _)

theorem states_eq (hβ : 0 ≤ β) : Thermal.states H q β =
    (Finset.univ.filter fun x : Coloring n q => 0 < pottsWeight G q β x).image (lift e) := by
  ext z
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := lift_surj e (Rising.Low.subspace H q β h)
    exact ⟨x, by simpa using (mem_states e hG hβ x).mp h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_states e hG hβ x).mpr (by simpa using hx)

theorem sum_states (hβ : 0 ≤ β) {g : Coloring n q → ℝ} {F : (V → ℕ) → ℝ}
    (h0 : ∀ x, ¬ 0 < pottsWeight G q β x → g x = 0)
    (h1 : ∀ x, 0 < pottsWeight G q β x → g x = F (lift e x)) :
    ∑ z ∈ Thermal.states H q β, F z = ∑ x, g x := by
  rw [states_eq e hG hβ, Finset.sum_image (lift_inj e).injOn]
  rw [← Finset.sum_subset (Finset.filter_subset (fun x => 0 < pottsWeight G q β x) _)
    (fun x _ hx => h0 x fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))]
  exact Finset.sum_congr rfl fun x hx => (h1 x (by simpa using hx)).symm

theorem gibbs_eq (hβ : 0 ≤ β) (x : Coloring n q) :
    Thermal.gibbs H q β (lift e x) = prob (pottsWeight G q β) x := by
  unfold Thermal.gibbs prob mass
  rw [weight_eq e hG, sum_states e hG hβ (g := pottsWeight G q β)
    (fun x hx => le_antisymm (not_lt.mp hx) (pow_nonneg hβ _))
    (fun x _ => (weight_eq e hG β x).symm)]

/-- Conditional laws agree on the support. -/
theorem conditional_eq (hβ : 0 ≤ β) (u v : V) {x y : Coloring n q}
    (hy : 0 < pottsWeight G q β y) :
    Rising.Low.conditional H q β {u,v} (lift e x) (lift e y) =
      redraw (pottsWeight G q β) {e u, e v} x y := by
  have hoff (z : Coloring n q) :
      Optimal.Split.outside {u,v} (lift e z) = Optimal.Split.outside {u,v} (lift e x) ↔
        agreeOff {e u, e v} x z := by
    constructor
    · intro h i hi
      have := congrFun h ⟨e.symm i, by simpa [Equiv.symm_apply_eq] using hi⟩
      simp only [Optimal.Split.outside, lift, Equiv.apply_symm_apply] at this
      exact (Fin.ext this).symm
    · intro h
      funext w
      have := h (e w.1) (by simpa using w.2)
      exact (congrArg Fin.val this).symm
  have hf (z : Coloring n q) (hz : 0 < pottsWeight G q β z) :
      lift e z ∈ Rising.Low.fiber H q β {u,v} (lift e x) ↔ agreeOff {e u, e v} x z := by
    rw [Rising.Low.fiber, Finset.mem_filter, hoff]
    exact and_iff_right ((mem_states e hG hβ z).mpr hz)
  have hs : ∑ z ∈ Rising.Low.fiber H q β {u,v} (lift e x), Thermal.weight H β z =
      ∑ z, if agreeOff {e u, e v} x z then pottsWeight G q β z else 0 := by
    rw [Rising.Low.fiber, Finset.sum_filter]
    refine sum_states e hG hβ ?_ ?_
    · intro z hz
      have : pottsWeight G q β z = 0 := le_antisymm (not_lt.mp hz) (pow_nonneg hβ _)
      simp [this]
    · intro z _
      simp only [hoff z, weight_eq e hG]
  unfold Rising.Low.conditional redraw
  rw [hs, weight_eq e hG]
  exact if_congr (hf y hy) rfl rfl

omit [DecidableEq V] in
theorem image_nbr (u : V) : nbr G (e u) = (H.neighborFinset u).map e.toEmbedding := by
  ext j
  simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    SimpleGraph.mem_neighborFinset, hG, Equiv.apply_symm_apply]

/-- One step of the two pair chains agrees on the support. -/
theorem kernel_eq (hβ : 0 ≤ β) (η : ℝ) {x y : Coloring n q}
    (hy : 0 < pottsWeight G q β y) :
    Rising.Low.kernel H q β η (lift e x) (lift e y) = pairStep G q β η x y := by
  have hn : Fintype.card V = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hk : Rising.Low.kernel H q β η (lift e x) (lift e y) =
      Rising.Low.draw H η fun p =>
        redraw (pottsWeight G q β) {e p.1, e p.2} x y := by
    unfold Rising.Low.kernel
    congr 1
    funext p
    exact conditional_eq e hG hβ p.1 p.2 hy
  rw [hk, Rising.Low.draw_rows, hn]
  unfold pairStep
  dsimp only
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  let F : V → ℝ := fun v => redraw (pottsWeight G q β) {e u, e v} x y
  have hF : F u = redraw (pottsWeight G q β) {e u} x y := by
    simp only [F, Finset.pair_eq_singleton]
  have hc : ∑ v, Rising.Low.chance H η u v * F v =
      (1-η) * F u + η * (∑ v ∈ Rising.Low.choices H u, F v) /
        (Rising.Low.choices H u).card := by
    unfold Rising.Low.chance
    simp only [add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
      div_mul_eq_mul_div]
  change ∑ v, Rising.Low.chance H η u v * F v = _
  rw [hc, hF]
  by_cases hne : (H.neighborFinset u).Nonempty
  · have hne' : (nbr G (e u)).Nonempty := by
      rw [image_nbr e hG]; exact hne.map
    rw [if_pos hne', Rising.Low.choices, if_pos hne, image_nbr e hG, Finset.sum_map,
      Finset.card_map]
    rfl
  · have hne' : ¬ (nbr G (e u)).Nonempty := by
      rw [image_nbr e hG]; simpa using hne
    rw [if_neg hne', Rising.Low.choices, if_neg hne, Finset.sum_singleton, hF,
      Finset.card_singleton]
    push_cast
    ring

omit hG in
theorem redraw_zero {W : Weight n q} {s : Finset (Fin n)} {x y : Coloring n q}
    (h : W y = 0) : redraw W s x y = 0 := by
  unfold redraw
  simp [h]

omit hG in
theorem pairStep_zero {x y : Coloring n q} (h : pottsWeight G q β y = 0) :
    pairStep G q β η x y = 0 := by
  unfold pairStep
  simp [redraw_zero h]

omit hG in
/-- The chain started in the support never charges a zero-weight column. -/
theorem steps_zero {x y : Coloring n q} (hx : 0 < pottsWeight G q β x)
    (h : pottsWeight G q β y = 0) (t : ℕ) : steps (pairStep G q β η) t x y = 0 := by
  cases t with
  | zero =>
    have : x ≠ y := by rintro rfl; exact hx.ne' h
    simp [steps, this]
  | succ t => simp [steps, pairStep_zero h]

theorem steps_eq (hβ : 0 ≤ β) (t : ℕ) {x : Coloring n q} (hx : 0 < pottsWeight G q β x) :
    ∀ y, 0 < pottsWeight G q β y →
    markovPow (Thermal.states H q β) (Rising.Low.kernel H q β η) t (lift e x) (lift e y) =
      steps (pairStep G q β η) t x y := by
  induction t with
  | zero =>
    intro y _
    simp [markovPow, steps, (lift_inj e).eq_iff]
  | succ t ih =>
    intro y hy
    rw [markovPow_succ_right _ _ t _ ((mem_states e hG hβ x).mpr hx) _
      ((mem_states e hG hβ y).mpr hy)]
    refine sum_states e hG hβ ?_ ?_
    · intro z hz
      rw [steps_zero hx (le_antisymm (not_lt.mp hz) (pow_nonneg hβ _)), zero_mul]
    · intro z hz
      rw [ih z hz, kernel_eq e hG hβ η hy]

theorem distance_eq (hβ : 0 ≤ β) (t : ℕ) {x : Coloring n q}
    (hx : 0 < pottsWeight G q β x) :
    Rising.Low.distance H q β η t (lift e x) =
      (∑ y, |steps (pairStep G q β η) t x y - prob (pottsWeight G q β) y|) / 2 := by
  unfold Rising.Low.distance
  rw [sum_states e hG hβ
    (g := fun y => |steps (pairStep G q β η) t x y - prob (pottsWeight G q β) y|)]
  · ring
  · intro y hy
    have h0 : pottsWeight G q β y = 0 := le_antisymm (not_lt.mp hy) (pow_nonneg hβ _)
    simp [steps_zero hx h0, prob, h0]
  · intro y hy
    rw [steps_eq e hG hβ t hx y hy, gibbs_eq e hG hβ]

/-- Total variation at time t is the same in both representations. -/
theorem near_iff (hβ : 0 ≤ β) (δ : ℝ) (t : ℕ) :
    near (pottsWeight G q β) (pairStep G q β η) δ t ↔ Rising.Low.near H q β η δ t := by
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := lift_surj e (Rising.Low.subspace H q β hz)
    have hx := (mem_states e hG hβ x).mp hz
    rw [distance_eq e hG hβ t hx]
    exact h x hx
  · intro h x hx
    rw [← distance_eq e hG hβ t hx]
    exact h _ ((mem_states e hG hβ x).mpr hx)

end Forest.Transport
