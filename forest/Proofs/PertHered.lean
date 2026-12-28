import Proofs.PertObs

/-! Variance bounds that hold under every pinning survive a product of bounded
perturbations, one factor at a time. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Pert

variable {n q : ℕ}

/-- Every function reads its own scope. -/
def Loc {ι : Type} (T : ι → Finset (Fin n)) (u : ι → Weight n q) : Prop :=
  ∀ j x y, (∀ i ∈ T j, x i = y i) → u j x = u j y

/-- The cost bound at every pinning. The functions in s are switched off. -/
def Cost {ι : Type} [Fintype ι] (W₀ W : Weight n q) (T : ι → Finset (Fin n)) (K : ι → ℝ)
    (s : Finset ι) : Prop :=
  ∀ (U : Finset (Fin n)) (x : Coloring n q), 0 < W₀ x → ∀ u : ι → Weight n q, Loc T u →
    (∀ j ∈ s, u j = 0) →
    vr (pin W U x) (fun y => ∑ j, u j y) ≤ ∑ j, K j * vr (pin W U x) (u j)

theorem cost_le {ι : Type} [Fintype ι] {w : Weight n q} (hw : ∀ x, 0 ≤ w x) {K : ι → ℝ}
    (hK : ∀ j, 0 ≤ K j) (u : ι → Weight n q) :
    ∑ j, K j * vr w (u j) ≤ ∑ x, w x * ∑ j, K j * u j x ^ 2 := by
  have e : ∑ x, w x * ∑ j, K j * u j x ^ 2 = ∑ j, K j * ∑ x, w x * u j x ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  rw [e]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hK j)
  simpa using vr_le hw (u j) 0

theorem cost_step {ι : Type} [Fintype ι] {W₀ W : Weight n q} (hW : ∀ x, 0 ≤ W x)
    (hsupp : ∀ x, 0 < W x → 0 < W₀ x) {T : ι → Finset (Fin n)} {K : ι → ℝ} (hK : ∀ j, 0 ≤ K j)
    {s : Finset ι} (h : Cost W₀ W T K s) {l : ι} (hl : l ∉ s) {α : ℝ} {R : Weight n q}
    (hα : α < 1) (hKl : 1 < K l) (hαK : α * K l ≤ 1)
    (hR : ∀ x, 1 - α ≤ R x ∧ R x ≤ 1) (hloc : ∀ x y, (∀ i ∈ T l, x i = y i) → R x = R y) :
    Cost W₀ (fun x => R x * W x) T K (insert l s) := by
  intro U x hx u hu h0
  set ν := pin W U x with hν
  have hνn : ∀ y, 0 ≤ ν y := pin_nn hW U x
  let cl : Coloring n q → Coloring n q := fun y i => if i ∈ T l then y i else x i
  have hRcl : ∀ y, R y = R (cl y) := fun y => hloc _ _ fun i hi => by simp [cl, hi]
  have hpin : pin (fun x => R x * W x) U x = fun y => R (cl y) * ν y := by
    funext y
    rw [← hRcl]
    simp only [hν, pin, mul_ite, mul_zero]
  rw [hpin]
  set w : Weight n q := fun y => R (cl y) * ν y with hw
  have hwn : ∀ y, 0 ≤ w y := fun y => mul_nonneg (by linarith [(hR (cl y)).1]) (hνn y)
  let m : ι → ℝ := fun j => (∑ y, w y * u j y) / ∑ y, w y
  let u' : ι → Weight n q := fun j y => u j y - m j
  have hu' : Loc T u' := fun j x y hxy => by simp only [u', hu j x y hxy]
  have h0' : ∀ j ∈ insert l s, u' j = 0 := by
    intro j hj
    funext y
    simp only [u', m, h0 j hj, Pi.zero_apply, mul_zero, sum_const_zero, zero_div, sub_zero]
  have hG : vr w (fun y => ∑ j, u j y) = vr w (fun y => ∑ j, u' j y) := by
    rw [← vr_add_const hwn (fun y => ∑ j, u' j y) (∑ j, m j)]
    congr 1
    funext y
    simp only [u', sum_sub_distrib]; ring
  have hB : ∑ j, K j * vr w (u j) = ∑ y, w y * ∑ j, K j * u' j y ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [vr_eq hwn, mul_sum]
    exact sum_congr rfl fun y _ => by simp only [u', m]; ring
  rw [hG, hB]
  refine tilt hνn cl (fun c => (hR c).1) (fun c => (hR c).2) hα hKl hαK _ _ (fun c => ?_)
    (fun v => ?_)
  · -- Pin the observation l.
    by_cases hc : ∃ y, cl y = c ∧ ν y ≠ 0
    · obtain ⟨y₀, hy₀, hy₁⟩ := hc
      have hy₂ : agreeOff U y₀ x := by
        by_contra hcon
        exact hy₁ (if_neg hcon)
      have hy₃ : 0 < W y₀ := by
        refine lt_of_le_of_ne (hW _) fun hcon => hy₁ ?_
        rw [hν, pin, if_pos hy₂, ← hcon]
      have hcut : cut ν cl c = pin W (U \ T l) y₀ := by
        funext y
        have hiff : (cl y = c ∧ agreeOff U y x) ↔ agreeOff (U \ T l) y y₀ := by
          rw [← hy₀]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hiT : i ∈ T l
            · have := congrFun h1 i
              simpa [cl, hiT] using this
            · have hiU : i ∉ U := fun hU => hi (mem_sdiff.mpr ⟨hU, hiT⟩)
              rw [h2 i hiU, hy₂ i hiU]
          · intro h1
            refine ⟨funext fun i => ?_, fun i hi => ?_⟩
            · by_cases hiT : i ∈ T l
              · simp only [cl, hiT, if_true]
                exact h1 i fun hc => (mem_sdiff.mp hc).2 hiT
              · simp [cl, hiT]
            · rw [h1 i fun hc => hi (mem_sdiff.mp hc).1, hy₂ i hi]
        unfold cut
        rw [hν]
        unfold pin
        by_cases h1 : cl y = c <;> by_cases h2 : agreeOff U y x
        · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, if_neg fun g => h2 (hiff.mpr g).2]
        · rw [if_neg h1, if_neg fun g => h1 (hiff.mpr g).1]
        · rw [if_neg h1, if_neg fun g => h1 (hiff.mpr g).1]
      rw [hcut]
      refine (h (U \ T l) y₀ (hsupp _ hy₃) u' hu'
        fun j hj => h0' j (mem_insert_of_mem hj)).trans ?_
      exact cost_le (pin_nn hW _ _) hK u'
    · push Not at hc
      have hz : cut ν cl c = fun _ => 0 := by
        funext y
        unfold cut
        split_ifs with h1
        · exact hc y h1
        · rfl
      rw [hz]
      simp [vr]
  · let u'' : ι → Weight n q := fun j y => u' j y + if j = l then v (cl y) else 0
    have hu'' : Loc T u'' := by
      intro j y z hyz
      simp only [u'', hu' j y z hyz]
      split_ifs with hj
      · subst hj
        have : cl y = cl z := by
          funext i
          simp only [cl]
          split_ifs with hi
          · exact hyz i hi
          · rfl
        rw [this]
      · rfl
    have h0'' : ∀ j ∈ s, u'' j = 0 := by
      intro j hj
      have hjl : j ≠ l := fun e => hl (e ▸ hj)
      funext y
      simp only [u'', hjl, if_false, add_zero, h0' j (mem_insert_of_mem hj)]
    have key := (h U x hx u'' hu'' h0'').trans (cost_le hνn hK u'')
    have e1 : (fun y => ∑ j, u'' j y) = fun y => ∑ j, u' j y + v (cl y) := by
      funext y
      simp only [u'', sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have e2 : ∀ y, ∑ j, K j * u'' j y ^ 2 = ∑ j, K j * u' j y ^ 2 + K l * v (cl y) ^ 2 := by
      intro y
      have : ∀ j, K j * u'' j y ^ 2 = K j * u' j y ^ 2 +
          if j = l then K l * v (cl y) ^ 2 else 0 := by
        intro j
        by_cases hj : j = l
        · subst hj
          have : u' j y = 0 := by rw [h0' j (mem_insert_self _ _)]; rfl
          simp only [u'', this, if_true]; ring
        · simp only [u'', hj, if_false, add_zero]
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [e1] at key
    refine key.trans_eq ?_
    simp only [e2, mul_add, sum_add_distrib]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun y _ => by ring

theorem cost_all {ι : Type} [Fintype ι] {W₀ : Weight n q} (hW : ∀ x, 0 ≤ W₀ x)
    {T : ι → Finset (Fin n)} {K : ι → ℝ} (hK : ∀ j, 0 ≤ K j) (h : Cost W₀ W₀ T K ∅)
    {α : ι → ℝ} {R : ι → Weight n q} (s : Finset ι)
    (hs : ∀ j ∈ s, α j < 1 ∧ 1 < K j ∧ α j * K j ≤ 1 ∧
      (∀ x, 1 - α j ≤ R j x ∧ R j x ≤ 1) ∧ ∀ x y, (∀ i ∈ T j, x i = y i) → R j x = R j y) :
    (∀ x, 0 ≤ (∏ j ∈ s, R j x) * W₀ x) ∧ Cost W₀ (fun x => (∏ j ∈ s, R j x) * W₀ x) T K s := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hW, h⟩
  | insert l s hl ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hs j (mem_insert_of_mem hj)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hs l (mem_insert_self _ _)
    have e : ∀ x, (∏ j ∈ insert l s, R j x) * W₀ x = R l x * ((∏ j ∈ s, R j x) * W₀ x) :=
      fun x => by rw [prod_insert hl, mul_assoc]
    simp only [e]
    refine ⟨fun x => mul_nonneg (by linarith [(g4 x).1]) (h1 x), ?_⟩
    refine cost_step h1 (fun x hx => ?_) hK h2 hl g1 g2 g3 g4 g5
    refine lt_of_le_of_ne (hW x) fun hc => ?_
    rw [← hc, mul_zero] at hx
    exact lt_irrefl _ hx

end Forest.Pert
