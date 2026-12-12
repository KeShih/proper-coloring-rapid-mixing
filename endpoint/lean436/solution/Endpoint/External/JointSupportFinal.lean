import Endpoint.External.JointSupportCompare
import Endpoint.Explore

/-! # The prescribing sweep and Proposition `support:joint`

Starting from `m_T` (`T = rounds D`; `T = 0` when `N = 0`), sweep the
singletons once more, killing whenever the current palette fails the floor
`a_s q` or, at `s ∈ B_low`, the additional floor `c γ_s q` (`finalFloor`). The
result is the subprobability `ν'_p = nuPrime D a b f`.

* `nuPrime_close`: `‖ν'_p - ν‖₁ ≤ errBound D f`, the explicit error
  `(T+1) Σ_s (2√(2D_s) + ν(A_s < a_s q)) + T · 4√D_isl + Σ_{B_low} ν(A_s < cγ_s q)`.
* `support_bound` is `eq:support`: for every `I`, exact supports `z_i`,
  `F ⊆ S` and prescribed colours,
  `ν'_p(Z_i = z_i (i ∈ I), X_s = x_s (s ∈ F)) ≤ ∏_{i ∈ I} D₀ w_i(z_i) ∏_{s ∈ F} σ_s`
  with `σ_s = 1/(c γ_s q)` on `B_low` and `1/(a_s q)` elsewhere
  (`singleFactor`); `singleFactor_le` gives the paper's form `C/(γ_s q)`,
  `C_H/q` with `C = 1/c`, `C_H = 1/min_s a_s`.
* `joint_instance`: the same bound as an instance of `Endpoint.Explore.Joint`
  for the blocks `Fin N ⊕ W` (islands, singletons) with labels the labelled
  supports, base cost `1` and block costs `blockBound`. `joint_instance_ext`
  is the same on the finset `Ω` (with `ν'_p` extended by zero, `nuPrimeExt`),
  and `transfer_ext` is the transfer `ν(E) ≤ ν'_p(E) + errBound` in the form of
  the hypothesis `herr` of `Endpoint.Explore.tail65`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The floors of the prescribing sweep: `a_s q`, and also `c γ_s q` on `B_low`. -/
def finalFloor (D : Data G q) (s : W) : ℝ :=
  max (roundFloor D s) (if s ∈ D.low then D.c * D.F.gamma s * q else 0)

/-- The subprobability `ν'_p` of `support:joint`. -/
def nuPrime (D : Data G q) (a b : ℕ) (f : (W → ℕ) → ℝ) : St G q → ℝ :=
  push (mRound D a b f (rounds D)) (sweep G q (finalFloor D) (order D))

/-- The singleton factor of `eq:support`: `1/(c γ_s q)` on `B_low`, `1/(a_s q)` elsewhere. -/
def singleFactor (D : Data G q) (s : W) : ℝ :=
  if s ∈ D.low then 1 / (D.c * D.F.gamma s * q) else 1 / roundFloor D s

variable (D : Data G q) {a b : ℕ} {f : (W → ℕ) → ℝ}

private theorem tv_add_le' {X : Type*} [Fintype X] (u v : X → ℝ) :
    tvNorm (fun y => u y + v y) ≤ tvNorm u + tvNorm v := by
  unfold tvNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => abs_add_le _ _

private theorem push_sub' {X : Type*} [Fintype X] (u v : X → ℝ) (K : X → X → ℝ) (y : X) :
    push (fun x => u x - v x) K y = push u K y - push v K y := by
  simp [push, sub_mul, Finset.sum_sub_distrib]

/-- `γ_s > 0` on the singletons. -/
private theorem gamma_pos' {s : W} (hs : s ∈ D.F.S) : 0 < D.F.gamma s := by
  unfold Fine.Setting.gamma
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hlt : ((univ : Finset (Fin D.F.N)).sup fun i => Fine.degIn G (D.F.Y i) s) < q := by
      rw [Finset.sup_lt_iff (by simpa using hq)]
      intro i _
      have h1 := D.F.attach i s hs
      have h2 := D.F.ηpos
      have : (Fine.degIn G (D.F.Y i) s : ℝ) < q := by nlinarith
      exact_mod_cast this
    have hlt' : ((((univ : Finset (Fin D.F.N)).sup fun i => Fine.degIn G (D.F.Y i) s : ℕ)) : ℝ) < q := by
      exact_mod_cast hlt
    rw [sub_pos, div_lt_one hqr]
    exact hlt'

private theorem floor_pos' (s : W) : 0 < D.floor s :=
  lt_of_lt_of_le D.aMin_pos (D.aMin_le_floor s)

private theorem singleFactor_nonneg' (s : W) : 0 ≤ singleFactor D s := by
  unfold singleFactor
  split_ifs with hl
  · have hs : s ∈ D.F.S := by
      unfold Data.low Fine.Setting.low at hl
      exact (Finset.mem_filter.mp hl).1
    have := gamma_pos' D hs
    have := D.c_pos
    positivity
  · unfold roundFloor
    have := floor_pos' D s
    positivity

private theorem roundFloor_pos' (hS : Scale D) (s : W) : 0 < roundFloor D s := by
  have h1 := hS.floor_q
  have h2 := D.aMin_le_floor s
  have h3 := D.aMin_pos
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  unfold roundFloor
  nlinarith

theorem nuPrime_sub (hf : finNormSq (Ω G (unifList q)) f = 1) :
    (∀ x, 0 ≤ nuPrime D a b f x) ∧ ∑ x, nuPrime D a b f x ≤ 1 := by
  obtain ⟨h0, h1⟩ := mRound_sub D (a := a) (b := b) hf (rounds D)
  obtain ⟨k0, k1⟩ := push_nonneg_mass (sweep_subMarkov (G := G) (q := q) (finalFloor D) (order D)) h0
  exact ⟨k0, k1.trans h1⟩

/-- `‖ν'_p - ν‖₁ ≤ errBound D f`. -/
theorem nuPrime_close (hf : finNormSq (Ω G (unifList q)) f = 1) :
    tvNorm (fun x => nuPrime D a b f x - nu G q f x) ≤ errBound D f := by
  set mT := mRound D a b f (rounds D) with hmT
  set K := sweep G q (finalFloor D) (order D) with hK
  have hsplit : (fun x => nuPrime D a b f x - nu G q f x) =
      fun y => push (fun x => mT x - nu G q f x) K y + (push (nu G q f) K y - nu G q f y) := by
    funext y
    simp only [nuPrime, push_sub']
    ring
  rw [hsplit]
  refine (tv_add_le' _ _).trans ?_
  have h1 := (tvNorm_push_le (sweep_subMarkov (G := G) (q := q) (finalFloor D) (order D))
    (fun x => mT x - nu G q f x)).trans (rounds_error D a b hf (rounds D))
  have h2 := sweep_error D hf (finalFloor D)
  have hfm : ∀ s, failMass G q f (finalFloor D) s ≤ failMass G q f (roundFloor D) s +
      (if s ∈ D.low then
        ∑ x : St G q with (palette G q x.1 s : ℝ) < D.c * D.F.gamma s * q, nu G q f x else 0) := by
    intro s
    unfold failMass finalFloor
    split_ifs with hs
    · simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := nu_nonneg (G := G) (q := q) f x
      simp only [lt_max_iff]
      split_ifs <;> first | linarith | tauto
    · simp only [Finset.sum_filter, add_zero]
      refine Finset.sum_le_sum fun x _ => ?_
      have := nu_nonneg (G := G) (q := q) f x
      have hp : (0 : ℝ) ≤ (palette G q x.1 s : ℝ) := Nat.cast_nonneg _
      simp only [lt_max_iff]
      split_ifs with h1 h2 <;> first | linarith | (exfalso; rcases h1 with h | h <;> linarith)
  have hlow : ∑ s ∈ D.F.S, (if s ∈ D.low then
        ∑ x : St G q with (palette G q x.1 s : ℝ) < D.c * D.F.gamma s * q, nu G q f x else 0) ≤
      lowFail D f := by
    rw [← Finset.sum_filter]
    unfold lowFail
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => (Finset.mem_filter.mp hs).2) ?_
    intro s _ _
    exact Finset.sum_nonneg fun x _ => nu_nonneg f x
  have h3 : ∑ s ∈ D.F.S, (2 * Real.sqrt (2 * siteEnergy G q f s) + failMass G q f (finalFloor D) s) ≤
      sweepErr D f + lowFail D f := by
    unfold sweepErr
    refine le_trans ?_ (add_le_add le_rfl hlow)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have := hfm s
    linarith
  unfold errBound
  nlinarith

/-- One killed heat-bath step at `s`: arriving with the prescribed colour `c` at `s`
costs at most `1/θ`, for events depending only on the colours off `s`. -/
private theorem step_prescribed' {θ : ℝ} (hθ : 0 < θ) (s : W) {m : St G q → ℝ}
    (hm : ∀ x, 0 ≤ m x) (E : Finset (St G q))
    (hE : ∀ x y : St G q, (∀ v, v ≠ s → x.1 v = y.1 v) → (x ∈ E ↔ y ∈ E)) (c : ℕ) :
    ∑ y ∈ E with y.1 s = c, push m (killedHeat G q θ s) y ≤ (∑ x ∈ E, m x) * (1 / θ) := by
  have key : ∀ x, ∑ y ∈ E with y.1 s = c, killedHeat G q θ s x y ≤
      if x ∈ E then 1 / θ else 0 := by
    intro x
    by_cases hx : x ∈ E
    · rw [if_pos hx]
      unfold killedHeat heat
      by_cases hp : θ ≤ (palette G q x.1 s : ℝ)
      · simp only [if_pos hp]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (((E.filter fun y => y.1 s = c).filter
            fun y : St G q => ∀ v, v ≠ s → y.1 v = x.1 v).card) ≤ 1 := by
          rw [Finset.card_le_one]
          intro y1 h1 y2 h2
          simp only [Finset.mem_filter] at h1 h2
          apply Subtype.ext
          funext v
          by_cases hv : v = s
          · subst hv; rw [h1.1.2, h2.1.2]
          · rw [h1.2 v hv, h2.2 v hv]
        have hpal : 1 / (palette G q x.1 s : ℝ) ≤ 1 / θ := one_div_le_one_div_of_le hθ hp
        have hpal0 : 0 ≤ 1 / (palette G q x.1 s : ℝ) := by positivity
        have hcard' : ((((E.filter fun y => y.1 s = c).filter
            fun y : St G q => ∀ v, v ≠ s → y.1 v = x.1 v).card : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        nlinarith
      · simp only [if_neg hp, Finset.sum_const_zero]
        exact (one_div_pos.mpr hθ).le
    · rw [if_neg hx]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter] at hy
      unfold killedHeat heat
      split_ifs with h1 h2
      · exact absurd ((hE x y fun v hv => (h2 v hv).symm).2 hy.1) hx
      · rfl
      · rfl
  calc ∑ y ∈ E with y.1 s = c, push m (killedHeat G q θ s) y
      = ∑ x, m x * ∑ y ∈ E with y.1 s = c, killedHeat G q θ s x y := by
        unfold push
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ x, m x * (if x ∈ E then 1 / θ else 0) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (hm x)
    _ = (∑ x ∈ E, m x) * (1 / θ) := by
        rw [Finset.sum_mul]
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- One killed heat-bath step at `s` does not increase the mass of an event depending
only on the colours off `s`. -/
private theorem step_mass' {θ : ℝ} (s : W) {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x)
    (E : Finset (St G q))
    (hE : ∀ x y : St G q, (∀ v, v ≠ s → x.1 v = y.1 v) → (x ∈ E ↔ y ∈ E)) :
    ∑ y ∈ E, push m (killedHeat G q θ s) y ≤ ∑ x ∈ E, m x := by
  have hK := killedHeat_subMarkov (G := G) (q := q) θ s
  have key : ∀ x, ∑ y ∈ E, killedHeat G q θ s x y ≤ if x ∈ E then 1 else 0 := by
    intro x
    by_cases hx : x ∈ E
    · rw [if_pos hx]
      exact (Finset.sum_le_univ_sum_of_nonneg fun y => hK.nonneg x y).trans (hK.row x)
    · rw [if_neg hx]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro y hy
      unfold killedHeat heat
      split_ifs with h1 h2
      · exact absurd ((hE x y fun v hv => (h2 v hv).symm).2 hy) hx
      · rfl
      · rfl
  calc ∑ y ∈ E, push m (killedHeat G q θ s) y
      = ∑ x, m x * ∑ y ∈ E, killedHeat G q θ s x y := by
        unfold push
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ x, m x * (if x ∈ E then 1 else 0) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (hm x)
    _ = ∑ x ∈ E, m x := by
        simp only [mul_ite, mul_zero, mul_one]
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- A sweep visiting each site of `l` once: given any past, surviving a redraw
with a prescribed colour costs at most `1/θ_s`. -/
theorem sweep_prescribed (θ : W → ℝ) (l : List W) (hl : l.Nodup) (hθ : ∀ s ∈ l, 0 < θ s)
    {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) (E : Finset (St G q))
    (hE : ∀ x y : St G q, (∀ v, v ∉ l → x.1 v = y.1 v) → (x ∈ E ↔ y ∈ E))
    (Fs : Finset W) (hF : Fs ⊆ l.toFinset) (lab : W → ℕ) :
    ∑ y ∈ E with ∀ s ∈ Fs, y.1 s = lab s, push m (sweep G q θ l) y ≤
      (∑ x ∈ E, m x) * ∏ s ∈ Fs, 1 / θ s := by
  induction l generalizing m E Fs with
  | nil =>
    have hF0 : Fs = ∅ := by simpa using hF
    subst hF0
    simp [sweep, chain]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have hθs : 0 < θ s := hθ s List.mem_cons_self
    have hθl : ∀ t ∈ l, 0 < θ t := fun t ht => hθ t (List.mem_cons_of_mem s ht)
    have hsweep : push m (sweep G q θ (s :: l)) =
        push (push m (killedHeat G q (θ s) s)) (sweep G q θ l) := by
      rw [show sweep G q θ (s :: l) = kcomp (killedHeat G q (θ s) s) (sweep G q θ l) from rfl,
        push_kcomp]
    rw [hsweep]
    have hm' : ∀ x, 0 ≤ push m (killedHeat G q (θ s) s) x :=
      (push_nonneg_mass (killedHeat_subMarkov (θ s) s) hm).1
    have hEs : ∀ x y : St G q, (∀ v, v ≠ s → x.1 v = y.1 v) → (x ∈ E ↔ y ∈ E) := fun x y h =>
      hE x y fun v hv => h v fun h' => hv (List.mem_cons.mpr (Or.inl h'))
    have hEl : ∀ x y : St G q, (∀ v, v ∉ l → x.1 v = y.1 v) → (x ∈ E ↔ y ∈ E) := fun x y h =>
      hE x y fun v hv => h v fun h' => hv (List.mem_cons_of_mem s h')
    have hprod0 : ∀ F' ⊆ l.toFinset, 0 ≤ ∏ t ∈ F', 1 / θ t := fun F' hF' =>
      Finset.prod_nonneg fun t ht => (one_div_pos.mpr (hθl t (List.mem_toFinset.mp (hF' ht)))).le
    by_cases hsF : s ∈ Fs
    · have hF' : Fs.erase s ⊆ l.toFinset := by
        intro t ht
        rw [Finset.mem_erase] at ht
        have := hF ht.2
        rw [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h ht.1
        · exact h
      have hE'l : ∀ x y : St G q, (∀ v, v ∉ l → x.1 v = y.1 v) →
          (x ∈ E.filter (fun y : St G q => y.1 s = lab s) ↔
            y ∈ E.filter (fun y : St G q => y.1 s = lab s)) := by
        intro x y h
        simp only [Finset.mem_filter]
        rw [hEl x y h, h s hl.1]
      have hfilter : (E.filter fun y : St G q => ∀ t ∈ Fs, y.1 t = lab t) =
          (E.filter fun y : St G q => y.1 s = lab s).filter
            fun y : St G q => ∀ t ∈ Fs.erase s, y.1 t = lab t := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hy, h⟩
          exact ⟨⟨hy, h s hsF⟩, fun t ht => h t ht.2⟩
        · rintro ⟨⟨hy, h1⟩, h⟩
          refine ⟨hy, fun t ht => ?_⟩
          by_cases hts : t = s
          · subst hts; exact h1
          · exact h t ⟨hts, ht⟩
      rw [hfilter]
      refine (ih hl.2 hθl hm' _ hE'l _ hF').trans ?_
      have hstep := step_prescribed' hθs s hm E hEs (lab s)
      rw [← Finset.mul_prod_erase Fs (fun t => 1 / θ t) hsF]
      calc (∑ x ∈ E with x.1 s = lab s, push m (killedHeat G q (θ s) s) x) *
            ∏ t ∈ Fs.erase s, 1 / θ t
          ≤ ((∑ x ∈ E, m x) * (1 / θ s)) * ∏ t ∈ Fs.erase s, 1 / θ t :=
            mul_le_mul_of_nonneg_right hstep (hprod0 _ hF')
        _ = _ := by ring
    · have hF' : Fs ⊆ l.toFinset := by
        intro t ht
        have := hF ht
        rw [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ ht) hsF
        · exact h
      refine (ih hl.2 hθl hm' E hEl Fs hF').trans ?_
      exact mul_le_mul_of_nonneg_right (step_mass' s hm E hEs) (hprod0 Fs hF')

/-- `eq:support`. -/
theorem support_bound (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1)
    (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W)
    (Fs : Finset W) (hF : Fs ⊆ D.F.S) (lab : W → ℕ) :
    ∑ x ∈ cyl D a b I z with ∀ s ∈ Fs, x.1 s = lab s, nuPrime D a b f x ≤
      Wt D I z * ∏ s ∈ Fs, singleFactor D s := by
  have hθ : ∀ s ∈ order D, 0 < finalFloor D s := fun s _ =>
    (roundFloor_pos' D hS s).trans_le (le_max_left _ _)
  have hl : (order D).Nodup := Finset.nodup_toList _
  have hlS : (order D).toFinset = D.F.S := Finset.toList_toFinset _
  have hE : ∀ x y : St G q, (∀ v, v ∉ order D → x.1 v = y.1 v) →
      (x ∈ cyl D a b I z ↔ y ∈ cyl D a b I z) := by
    intro x y h
    have hY : ∀ i, supp (D.F.Y i) a b x.1 = supp (D.F.Y i) a b y.1 := by
      intro i
      have hv : ∀ v ∈ D.F.Y i, x.1 v = y.1 v := fun v hv => h v (by
        rw [order, Finset.mem_toList]
        exact Finset.disjoint_left.mp (D.F.singles i) hv)
      unfold supp
      exact Prod.ext (Finset.filter_congr fun v hv' => by rw [hv v hv'])
        (Finset.filter_congr fun v hv' => by rw [hv v hv'])
    simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and, hY]
  have hm := (mRound_sub D (a := a) (b := b) hf (rounds D)).1
  have hsw := sweep_prescribed (G := G) (q := q) (finalFloor D) (order D) hl hθ hm
    (cyl D a b I z) hE Fs (hlS ▸ hF) lab
  have hdom := dominated_rounds D hS hab ha hb hf I z
  rw [one_mul] at hdom
  have hsum0 : 0 ≤ ∑ x ∈ cyl D a b I z, mRound D a b f (rounds D) x :=
    Finset.sum_nonneg fun x _ => hm x
  have hprod : ∏ s ∈ Fs, 1 / finalFloor D s ≤ ∏ s ∈ Fs, singleFactor D s := by
    refine Finset.prod_le_prod₀ (fun s hs => (one_div_pos.mpr (hθ s ?_)).le) fun s hs => ?_
    · rw [← List.mem_toFinset, hlS]; exact hF hs
    · have hr := roundFloor_pos' D hS s
      unfold singleFactor finalFloor
      split_ifs with hlow
      · have hs' : s ∈ D.F.S := hF hs
        have := gamma_pos' D hs'
        have := D.c_pos
        have hq : (0 : ℝ) < q := by have := hS.q_large; exact_mod_cast (by omega : 0 < q)
        exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      · rw [max_eq_left hr.le]
  have hprod0 : 0 ≤ ∏ s ∈ Fs, 1 / finalFloor D s :=
    Finset.prod_nonneg fun s hs => (one_div_pos.mpr (hθ s (by
      rw [← List.mem_toFinset, hlS]; exact hF hs))).le
  calc ∑ x ∈ cyl D a b I z with ∀ s ∈ Fs, x.1 s = lab s, nuPrime D a b f x
      ≤ (∑ x ∈ cyl D a b I z, mRound D a b f (rounds D) x) * ∏ s ∈ Fs, 1 / finalFloor D s := hsw
    _ ≤ Wt D I z * ∏ s ∈ Fs, singleFactor D s :=
        mul_le_mul hdom hprod hprod0 (hsum0.trans hdom)

/-- Proposition `support:joint` with explicit error. -/
theorem support_joint (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∃ ν' : St G q → ℝ, (∀ x, 0 ≤ ν' x) ∧ ∑ x, ν' x ≤ 1 ∧
      tvNorm (fun x => ν' x - nu G q f x) ≤ errBound D f ∧
      ∀ (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W)
        (Fs : Finset W), Fs ⊆ D.F.S → ∀ lab : W → ℕ,
        ∑ x ∈ cyl D a b I z with ∀ s ∈ Fs, x.1 s = lab s, ν' x ≤
          Wt D I z * ∏ s ∈ Fs, singleFactor D s :=
  ⟨nuPrime D a b f, (nuPrime_sub D hf).1, (nuPrime_sub D hf).2, nuPrime_close D hf,
    fun I z Fs hF lab => support_bound D hS hab ha hb hf I z Fs hF lab⟩

/-- The paper's constants: `C = 1/c` on `B_low` and `C_H = 1/min_s a_s` elsewhere. -/
theorem singleFactor_le (hq : 0 < q) {s : W} (hs : s ∈ D.F.S) :
    0 ≤ singleFactor D s ∧
      singleFactor D s ≤ if s ∈ D.low then (1 / D.c) / (D.F.gamma s * q) else (1 / D.aMin) / q := by
  refine ⟨singleFactor_nonneg' D s, ?_⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  unfold singleFactor
  split_ifs with hl
  · rw [div_div, mul_assoc]
  · unfold roundFloor
    rw [div_div]
    have ha := D.aMin_pos
    have hfl := D.aMin_le_floor s
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The labelled support of each block: islands `inl i`, singletons `inr s`. -/
def blockLabel (D : Data G q) (a b : ℕ) : Fin D.F.N ⊕ W → (W → ℕ) → Finset W × Finset W
  | Sum.inl i, x => supp (D.F.Y i) a b x
  | Sum.inr s, x => supp {s} a b x

/-- All blocks: the islands and the singletons. -/
def blocks (D : Data G q) : Finset (Fin D.F.N ⊕ W) := (univ : Finset (Fin D.F.N)).disjSum D.F.S

/-- The block costs: `D₀ w_i` on islands; on a singleton `1` for the empty label,
`singleFactor` for a user of either colour, and `0` otherwise. -/
def blockBound (D : Data G q) : Fin D.F.N ⊕ W → Finset W × Finset W → ℝ
  | Sum.inl i, z => D0 D * weight G q (D.F.Y i) z
  | Sum.inr s, z =>
    if z = (∅, ∅) then 1 else if z = ({s}, ∅) ∨ z = (∅, {s}) then singleFactor D s else 0

theorem blockBound_nonneg (k : Fin D.F.N ⊕ W) (z : Finset W × Finset W) :
    0 ≤ blockBound D k z := by
  cases k with
  | inl i =>
    simp only [blockBound]
    exact mul_nonneg (by linarith [(D0_spec D).2]) (weight_nonneg _ _)
  | inr s =>
    simp only [blockBound]
    split_ifs
    · exact zero_le_one
    · exact singleFactor_nonneg' D s
    · exact le_rfl

/-- `eq:support` as a joint product bound on cylinder events of all blocks. -/
theorem joint_instance (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    Endpoint.Explore.Joint (univ : Finset (St G q)) (nuPrime D a b f)
      (fun k x => blockLabel D a b k x.1) (blocks D) 1 (blockBound D) := by
  intro t ht z
  dsimp only
  have hnu := (nuPrime_sub D (a := a) (b := b) hf).1
  have hlab : ∀ (s : W) (x : W → ℕ), blockLabel D a b (Sum.inr s) x = (∅, ∅) ∨
      (blockLabel D a b (Sum.inr s) x = ({s}, ∅) ∧ x s = a) ∨
      (blockLabel D a b (Sum.inr s) x = (∅, {s}) ∧ x s = b) := by
    intro s x
    simp only [blockLabel, supp]
    by_cases h1 : x s = a
    · have h2 : x s ≠ b := h1 ▸ hab
      right; left
      simp [Finset.filter_singleton, h1, hab]
    · by_cases h2 : x s = b
      · right; right
        simp [Finset.filter_singleton, h2, hab.symm]
      · left
        simp [Finset.filter_singleton, h1, h2]
  by_cases hbad : ∃ s, Sum.inr s ∈ t ∧ z (Sum.inr s) ≠ (∅, ∅) ∧ z (Sum.inr s) ≠ ({s}, ∅) ∧
      z (Sum.inr s) ≠ (∅, {s})
  · obtain ⟨s, hst, h1, h2, h3⟩ := hbad
    have hzero : ∀ x : St G q,
        (∏ k ∈ t, if blockLabel D a b k x.1 = z k then (1 : ℝ) else 0) = 0 := by
      intro x
      apply Finset.prod_eq_zero hst
      rw [if_neg]
      intro he
      rcases hlab s x.1 with h | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at he
      · exact h1 he.symm
      · exact h2 he.symm
      · exact h3 he.symm
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg zero_le_one (Finset.prod_nonneg fun k _ => blockBound_nonneg D k (z k))
  · push Not at hbad
    set I := t.toLeft with hI
    set T := t.toRight with hT
    set Fs := T.filter fun s => z (Sum.inr s) ≠ (∅, ∅) with hFs
    set lab : W → ℕ := fun s => if z (Sum.inr s) = ({s}, ∅) then a else b with hlabdef
    have hTS : T ⊆ D.F.S := by
      intro s hs
      have := ht (Finset.mem_toRight.mp hs)
      simpa [blocks] using this
    have hFsS : Fs ⊆ D.F.S := (Finset.filter_subset _ _).trans hTS
    have hsb := support_bound D hS hab ha hb hf I (fun i => z (Sum.inl i)) Fs hFsS lab
    have hR : (∏ k ∈ t, blockBound D k (z k)) =
        Wt D I (fun i => z (Sum.inl i)) * ∏ s ∈ Fs, singleFactor D s := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := t)]
      rw [Finset.prod_disjSum]
      congr 1
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [blockBound]
      by_cases h0 : z (Sum.inr s) = (∅, ∅)
      · simp [h0]
      · rw [if_neg h0, if_pos h0, if_pos]
        by_contra hc
        push Not at hc
        exact hc.2 (hbad s (Finset.mem_toRight.mp hs) h0 hc.1)
    have hL : ∀ x : St G q,
        (∏ k ∈ t, if blockLabel D a b k x.1 = z k then (1 : ℝ) else 0) ≤
          if x ∈ (cyl D a b I (fun i => z (Sum.inl i))).filter
            (fun x : St G q => ∀ s ∈ Fs, x.1 s = lab s) then 1 else 0 := by
      intro x
      rw [Finset.prod_boole]
      split_ifs with h1 h2 <;> try norm_num
      exfalso
      apply h2
      simp only [Finset.mem_filter, cyl, Finset.mem_univ, true_and]
      refine ⟨fun i hi => h1 (Sum.inl i) (Finset.mem_toLeft.mp hi), fun s hs => ?_⟩
      rw [Finset.mem_filter] at hs
      have hl := h1 (Sum.inr s) (Finset.mem_toRight.mp hs.1)
      rcases hlab s x.1 with h | ⟨h, hx⟩ | ⟨h, hx⟩
      · exact absurd (hl.symm.trans h) hs.2
      · simp only [lab]
        rw [if_pos (hl.symm.trans h)]
        exact hx
      · simp only [lab]
        rw [if_neg]
        · exact hx
        · rw [← hl, h]
          simp
    calc ∑ x ∈ univ, nuPrime D a b f x *
          ∏ k ∈ t, (if blockLabel D a b k x.1 = z k then (1 : ℝ) else 0)
        ≤ ∑ x ∈ univ, nuPrime D a b f x *
          (if x ∈ (cyl D a b I (fun i => z (Sum.inl i))).filter
            (fun x : St G q => ∀ s ∈ Fs, x.1 s = lab s) then 1 else 0) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hL x) (hnu x)
      _ = ∑ x ∈ cyl D a b I (fun i => z (Sum.inl i)) with ∀ s ∈ Fs, x.1 s = lab s,
            nuPrime D a b f x := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ _ := hsb
      _ = 1 * ∏ k ∈ t, blockBound D k (z k) := by rw [hR, one_mul]

/-- `ν'_p` as a function on all colourings, zero off `Ω`. -/
def nuPrimeExt (D : Data G q) (a b : ℕ) (f : (W → ℕ) → ℝ) : (W → ℕ) → ℝ := fun x =>
  if h : x ∈ Ω G (unifList q) then nuPrime D a b f ⟨x, h⟩ else 0

/-- `joint_instance` on the finset `Ω` of proper colourings. -/
theorem joint_instance_ext (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    Endpoint.Explore.Joint (Ω G (unifList q)) (nuPrimeExt D a b f) (blockLabel D a b)
      (blocks D) 1 (blockBound D) := by
  intro t ht z
  have h := joint_instance D hS hab ha hb hf t ht z
  rw [← Finset.sum_coe_sort (Ω G (unifList q))]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [nuPrimeExt, x.2]

/-- The joint bound on a cylinder of further prescribed blocks `t0`, with base cost the
product of their block costs (the form of the hypothesis `hjoint` of
`Endpoint.Explore.tail65` when a record prescribes the labels of `t0`). -/
theorem joint_instance_cond (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    (hf : finNormSq (Ω G (unifList q)) f = 1)
    (t0 : Finset (Fin D.F.N ⊕ W)) (ht0 : t0 ⊆ blocks D) (z0 : Fin D.F.N ⊕ W → Finset W × Finset W)
    (s : Finset (Fin D.F.N ⊕ W)) (hs : s ⊆ blocks D) (hst : Disjoint s t0) :
    Endpoint.Explore.Joint
      ((Ω G (unifList q)).filter fun x => ∀ k ∈ t0, blockLabel D a b k x = z0 k)
      (nuPrimeExt D a b f) (blockLabel D a b) s (∏ k ∈ t0, blockBound D k (z0 k)) (blockBound D) := by
  intro t hts z
  have hdisj : Disjoint t t0 := Finset.disjoint_of_subset_left hts hst
  set z' : Fin D.F.N ⊕ W → Finset W × Finset W := fun k => if k ∈ t0 then z0 k else z k with hz'
  have h := joint_instance_ext D hS hab ha hb hf (t ∪ t0)
    (Finset.union_subset (hts.trans hs) ht0) z'
  have e1 : ∀ x, (∏ k ∈ t ∪ t0, if blockLabel D a b k x = z' k then (1 : ℝ) else 0) =
      if (∀ k ∈ t0, blockLabel D a b k x = z0 k) then
        ∏ k ∈ t, (if blockLabel D a b k x = z k then (1 : ℝ) else 0) else 0 := by
    intro x
    rw [Finset.prod_union hdisj]
    have p1 : ∏ k ∈ t, (if blockLabel D a b k x = z' k then (1 : ℝ) else 0) =
        ∏ k ∈ t, (if blockLabel D a b k x = z k then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun k hk => by
        have : k ∉ t0 := Finset.disjoint_left.mp hdisj hk
        simp only [z', if_neg this]
    have p2 : ∏ k ∈ t0, (if blockLabel D a b k x = z' k then (1 : ℝ) else 0) =
        if (∀ k ∈ t0, blockLabel D a b k x = z0 k) then 1 else 0 := by
      split_ifs with hall
      · exact Finset.prod_eq_one fun k hk => by simp [z', hk, hall k hk]
      · push Not at hall
        obtain ⟨k, hk, hne⟩ := hall
        exact Finset.prod_eq_zero hk (by simp [z', hk, hne])
    rw [p1, p2]
    split_ifs <;> simp
  have e2 : (∏ k ∈ t ∪ t0, blockBound D k (z' k)) =
      (∏ k ∈ t0, blockBound D k (z0 k)) * ∏ k ∈ t, blockBound D k (z k) := by
    rw [Finset.prod_union hdisj, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun k hk => by simp only [z', if_pos hk]
    · exact Finset.prod_congr rfl fun k hk => by
        have : k ∉ t0 := Finset.disjoint_left.mp hdisj hk
        simp only [z', if_neg this]
  rw [Finset.sum_filter]
  calc ∑ x ∈ Ω G (unifList q), (if (∀ k ∈ t0, blockLabel D a b k x = z0 k) then
        nuPrimeExt D a b f x * ∏ k ∈ t, (if blockLabel D a b k x = z k then (1 : ℝ) else 0)
        else 0)
      = ∑ x ∈ Ω G (unifList q), nuPrimeExt D a b f x *
          ∏ k ∈ t ∪ t0, (if blockLabel D a b k x = z' k then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [e1]
        split_ifs <;> simp
    _ ≤ 1 * ∏ k ∈ t ∪ t0, blockBound D k (z' k) := h
    _ = _ := by rw [one_mul, e2]

/-- Transfer of events from `ν'_p` to `ν`, in the form used by `Endpoint.Explore.tail65`. -/
theorem transfer_ext (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∀ E ⊆ Ω G (unifList q), ∑ x ∈ E, f x ^ 2 / ((Ω G (unifList q)).card : ℝ) ≤
      ∑ x ∈ E, nuPrimeExt D a b f x + errBound D f := by
  intro E hE
  have hc := nuPrime_close D (a := a) (b := b) hf
  have h1 : ∑ x ∈ E, (f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt D a b f x) ≤
      ∑ x ∈ Ω G (unifList q), |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt D a b f x| := by
    calc _ ≤ ∑ x ∈ E, |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt D a b f x| :=
          Finset.sum_le_sum fun x _ => le_abs_self _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => abs_nonneg _
  have h2 : ∑ x ∈ Ω G (unifList q), |f x ^ 2 / ((Ω G (unifList q)).card : ℝ) - nuPrimeExt D a b f x| =
      tvNorm (fun x => nuPrime D a b f x - nu G q f x) := by
    unfold tvNorm
    rw [← Finset.sum_coe_sort (Ω G (unifList q))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_sub_comm]
    simp [nuPrimeExt, nu, x.2]
  rw [Finset.sum_sub_distrib] at h1
  linarith

end

end Endpoint.External.JointSupport
