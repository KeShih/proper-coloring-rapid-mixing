import Proofs.LowerWeights

/-! Heat-bath updates of blocks of at most two sites are Hamming-Lipschitz with
constant 1 + 8/(εn), for every graph in the surplus range. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Low

variable {n q : ℕ}

/-- Couplings are used in dual form: compare two means through a common part. -/
theorem dual {ι : Type} (T : Finset ι) (p p' μ h h' : ι → ℝ) {A B : ℝ}
    (h0 : ∀ c ∈ T, 0 ≤ μ c) (h1 : ∀ c ∈ T, μ c ≤ p c) (h2 : ∀ c ∈ T, μ c ≤ p' c)
    (hp : ∑ c ∈ T, p c = 1) (hp' : ∑ c ∈ T, p' c = 1)
    (hA : ∀ c ∈ T, 0 < μ c → h c - h' c ≤ A)
    (hAB : ∀ c ∈ T, ∀ c' ∈ T, 0 < p c → 0 < p' c' → h c - h' c' ≤ A + B) :
    ∑ c ∈ T, p c * h c - ∑ c ∈ T, p' c * h' c ≤ A + B * (1 - ∑ c ∈ T, μ c) := by
  set r := 1 - ∑ c ∈ T, μ c with hr
  have r1 : ∑ c ∈ T, (p c - μ c) = r := by rw [sum_sub_distrib, hp]
  have r2 : ∑ c ∈ T, (p' c - μ c) = r := by rw [sum_sub_distrib, hp']
  have hr0 : 0 ≤ r := by
    rw [← r1]; exact sum_nonneg fun c hc => sub_nonneg.mpr (h1 c hc)
  have hres : ∑ c ∈ T, (p c - μ c) * h c - ∑ c ∈ T, (p' c - μ c) * h' c ≤ r * (A + B) := by
    rcases hr0.eq_or_lt with hz | hz
    · have e1 := (sum_eq_zero_iff_of_nonneg
        (fun c hc => sub_nonneg.mpr (h1 c hc))).mp (r1.trans hz.symm)
      have e2 := (sum_eq_zero_iff_of_nonneg
        (fun c hc => sub_nonneg.mpr (h2 c hc))).mp (r2.trans hz.symm)
      rw [sum_eq_zero (fun c hc => by rw [e1 c hc, zero_mul]),
        sum_eq_zero (fun c hc => by rw [e2 c hc, zero_mul]), ← hz]
      simp
    · refine le_of_mul_le_mul_left ?_ hz
      calc r * (∑ c ∈ T, (p c - μ c) * h c - ∑ c ∈ T, (p' c - μ c) * h' c)
          = ∑ c ∈ T, ∑ c' ∈ T, ((p c - μ c) * (p' c' - μ c')) * (h c - h' c') := by
            have e1 : ∑ c ∈ T, ∑ c' ∈ T, ((p c - μ c) * (p' c' - μ c')) * h c =
                r * ∑ c ∈ T, (p c - μ c) * h c := by
              rw [mul_sum]
              refine sum_congr rfl fun c _ => ?_
              rw [← r2, sum_mul]
              exact sum_congr rfl fun c' _ => by ring
            have e2 : ∑ c ∈ T, ∑ c' ∈ T, ((p c - μ c) * (p' c' - μ c')) * h' c' =
                r * ∑ c ∈ T, (p' c - μ c) * h' c := by
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun c _ => ?_
              rw [← r1, sum_mul]
              exact sum_congr rfl fun c' _ => by ring
            simp only [mul_sub (_ * _), sum_sub_distrib, e1, e2]
            ring
        _ ≤ ∑ c ∈ T, ∑ c' ∈ T, ((p c - μ c) * (p' c' - μ c')) * (A + B) := by
            refine sum_le_sum fun c hc => sum_le_sum fun c' hc' => ?_
            have a1 := sub_nonneg.mpr (h1 c hc)
            have a2 := sub_nonneg.mpr (h2 c' hc')
            rcases a1.eq_or_lt with b1 | b1
            · rw [← b1]; simp
            rcases a2.eq_or_lt with b2 | b2
            · rw [← b2]; simp
            exact mul_le_mul_of_nonneg_left (hAB c hc c' hc'
              (by linarith [h0 c hc]) (by linarith [h0 c' hc'])) (mul_nonneg a1 a2)
        _ = r * (r * (A + B)) := by
            simp only [← sum_mul, ← mul_sum, r1, r2]; ring
  have hcom : ∑ c ∈ T, μ c * (h c - h' c) ≤ ∑ c ∈ T, μ c * A := by
    refine sum_le_sum fun c hc => ?_
    rcases (h0 c hc).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hA c hc hz) hz.le
  have hsum : ∑ c ∈ T, p c * h c - ∑ c ∈ T, p' c * h' c =
      ∑ c ∈ T, μ c * (h c - h' c) +
        (∑ c ∈ T, (p c - μ c) * h c - ∑ c ∈ T, (p' c - μ c) * h' c) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib]; ring
  rw [hsum]
  rw [← sum_mul, show ∑ c ∈ T, μ c = 1 - r by rw [hr]; ring] at hcom
  nlinarith

def paste (s : Finset (Fin n)) (y c : Coloring n q) : Coloring n q :=
  fun i => if i ∈ s then c i else y i

theorem paste_eq {s : Finset (Fin n)} {x c : Coloring n q} (h : agreeOff s x c) :
    paste s x c = c := by
  funext i
  unfold paste
  split_ifs with hi
  · rfl
  · exact h i hi

theorem paste_agree (s : Finset (Fin n)) (y c : Coloring n q) : agreeOff s y (paste s y c) :=
  fun _ hi => (if_neg hi).symm

theorem reindex (s : Finset (Fin n)) (x y : Coloring n q) (φ : Coloring n q → ℝ) :
    ∑ z ∈ univ.filter (fun z => agreeOff s y z), φ z =
      ∑ c ∈ univ.filter (fun c => agreeOff s x c), φ (paste s y c) := by
  symm
  refine sum_nbij' (paste s y) (paste s x) ?_ ?_ ?_ ?_ ?_
  · intro c _; simpa using paste_agree s y c
  · intro c _; simpa using paste_agree s x c
  · intro c hc
    have hc' : agreeOff s x c := by simpa using hc
    funext i
    by_cases hi : i ∈ s
    · simp [paste, hi]
    · simp [paste, hi, hc' i hi]
  · intro c hc
    have hc' : agreeOff s y c := by simpa using hc
    funext i
    by_cases hi : i ∈ s
    · simp [paste, hi]
    · simp [paste, hi, hc' i hi]
  · intro c _; rfl

theorem op_redraw (W : Weight n q) (s : Finset (Fin n)) (x y : Coloring n q) (f : Weight n q) :
    op (redraw W s) f y =
      ∑ c ∈ univ.filter (fun c => agreeOff s x c),
        (W (paste s y c) / ∑ d ∈ univ.filter (fun c => agreeOff s x c), W (paste s y d)) *
          f (paste s y c) := by
  unfold op redraw
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [reindex s x y (fun z => W z / (∑ z ∈ univ.filter (fun z => agreeOff s y z), W z) * f z),
    reindex s x y W]

/-- Number of discrepancies seen by the block, with multiplicity. -/
def seen (G : Graph n) (x y : Coloring n q) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ nbr G i, if x j ≠ y j then (1:ℝ) else 0

theorem block_lip (G : Graph n) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {S : ℝ}
    (hSe : S = q - (1-β) * degMax G) (hS : 0 < S) {s : Finset (Fin n)} (hs : s.card ≤ 2)
    {f : Weight n q} {l : ℝ} (hl : 0 ≤ l) (hf : LipOn (pottsWeight G q β) f l)
    {x y : Coloring n q} (hx : 0 < pottsWeight G q β x) (hy : 0 < pottsWeight G q β y) :
    op (redraw (pottsWeight G q β) s) f x - op (redraw (pottsWeight G q β) s) f y ≤
      l * (hd x y + 4 * ((1-β) * seen G x y s / S)) := by
  set W := pottsWeight G q β with hW
  set T := univ.filter (fun c : Coloring n q => agreeOff s x c) with hT
  have hTm : ∀ c, c ∈ T ↔ agreeOff s x c := fun c => by simp [hT]
  let P₁ : Fin n × Fin n → Prop := fun e => e.1 ∉ s ∧ e.2 ∉ s
  let P₃ : Fin n × Fin n → Prop := fun e =>
    (e.1 ∈ s ∧ e.2 ∉ s ∧ x e.2 ≠ y e.2) ∨ (e.2 ∈ s ∧ e.1 ∉ s ∧ x e.1 ≠ y e.1)
  let E₁ := (edges G).filter P₁
  let F := (edges G).filter fun e => ¬ P₁ e
  let E₃ := F.filter P₃
  let E₂ := F.filter fun e => ¬ P₃ e
  have hsplit : ∀ z : Coloring n q, W z = pw β E₁ z * (pw β E₃ z * pw β E₂ z) := by
    intro z
    rw [hW, weight_eq, ← pw_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq,
      ← pw_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  have hsub₂ : E₂ ⊆ edges G := (filter_subset _ _).trans (filter_subset _ _)
  have hsub₃ : E₃ ⊆ edges G := (filter_subset _ _).trans (filter_subset _ _)
  let w : Coloring n q → ℝ := fun c => pw β E₂ c
  let a : Coloring n q → Coloring n q → ℝ := fun u c => pw β E₃ (paste s u c)
  have w0 : ∀ c, 0 ≤ w c := fun c => pw_nn h0
  have a0 : ∀ u c, 0 ≤ a u c := fun u c => pw_nn h0
  have a1 : ∀ u c, a u c ≤ 1 := fun u c => pw_le_one h0 h1
  -- Factorization after a block update from either boundary.
  have hfac : ∀ u, (∀ i, i ∉ s → x i = y i → u i = x i) → ∀ c ∈ T,
      W (paste s u c) = pw β E₁ u * (a u c * w c) := by
    intro u hu c hc
    have hc' := (hTm c).mp hc
    rw [hsplit]
    congr 1
    · refine pw_congr fun e he => ?_
      obtain ⟨-, he1, he2⟩ := mem_filter.mp he
      simp only [paste, he1, he2, if_false]
    · congr 1
      refine pw_congr fun e he => ?_
      obtain ⟨he', he3⟩ := mem_filter.mp he
      obtain ⟨-, he1⟩ := mem_filter.mp he'
      have hv : ∀ v, (v ∉ s → x v = y v) → paste s u c v = c v := by
        intro v hv
        unfold paste
        split_ifs with hvs
        · rfl
        · rw [hu v hvs (hv hvs), hc' v hvs]
      have h₁ : e.1 ∉ s → x e.1 = y e.1 := by
        intro h
        by_contra hne
        exact he3 (Or.inr ⟨by_contra fun h' => he1 ⟨h, h'⟩, h, hne⟩)
      have h₂ : e.2 ∉ s → x e.2 = y e.2 := by
        intro h
        by_contra hne
        exact he3 (Or.inl ⟨by_contra fun h' => he1 ⟨h', h⟩, h, hne⟩)
      rw [hv _ h₁, hv _ h₂]
  have hκ : ∀ u, 0 < W u → 0 < pw β E₁ u := by
    intro u hu
    rw [hsplit] at hu
    exact lt_of_le_of_ne (pw_nn h0) fun h => by rw [← h, zero_mul] at hu; exact lt_irrefl _ hu
  have hxT : x ∈ T := (hTm x).mpr fun _ _ => rfl
  let Z := ∑ c ∈ T, w c
  have hZ : 0 < Z := by
    refine sum_pos' (fun c _ => w0 c) ⟨x, hxT, ?_⟩
    have := hx
    rw [hsplit] at this
    exact lt_of_le_of_ne (w0 x) fun h => by
      rw [show pw β E₂ x = 0 from h.symm, mul_zero, mul_zero] at this
      exact lt_irrefl _ this
  -- The deficit of either boundary.
  let θ := (1-β) * E₃.card / S
  have hdef : ∀ u, ∑ c ∈ T, w c * (1 - a u c) ≤ θ * Z := by
    intro u
    calc ∑ c ∈ T, w c * (1 - a u c)
        ≤ ∑ c ∈ T, w c * ((1-β) * ∑ e ∈ E₃,
            if paste s u c e.1 = paste s u c e.2 then (1:ℝ) else 0) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (one_sub_pw h0) (w0 c)
      _ = (1-β) * ∑ e ∈ E₃, ∑ c ∈ T,
            if paste s u c e.1 = paste s u c e.2 then w c else 0 := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_left_comm, mul_sum]
          congr 1
          exact sum_congr rfl fun e _ => by split_ifs <;> simp
      _ ≤ (1-β) * ∑ e ∈ E₃, Z / S := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) (by linarith)
          rw [le_div_iff₀' hS, hSe]
          rcases (mem_filter.mp he).2 with ⟨h₁, h₂, -⟩ | ⟨h₂, h₁, -⟩
          · refine le_trans (le_of_eq ?_) (fiber_mass h0 h1 G hsub₂ h₁ x (u e.2))
            simp only [paste, h₁, h₂, if_true, if_false]; rfl
          · refine le_trans (le_of_eq ?_) (fiber_mass h0 h1 G hsub₂ h₂ x (u e.1))
            simp only [paste, h₁, h₂, if_true, if_false, eq_comm (a := u e.1)]; rfl
      _ = θ * Z := by simp only [sum_const, nsmul_eq_mul, θ]; ring
  -- The two conditional laws.
  let N : Coloring n q → ℝ := fun u => ∑ c ∈ T, a u c * w c
  let p : Coloring n q → Coloring n q → ℝ := fun u c =>
    W (paste s u c) / ∑ d ∈ T, W (paste s u d)
  have hlaw : ∀ u, 0 < W u → (∀ i, i ∉ s → x i = y i → u i = x i) →
      0 < N u ∧ ∀ c ∈ T, p u c = a u c * w c / N u := by
    intro u hu hux
    have hk := hκ u hu
    have hsum : ∑ d ∈ T, W (paste s u d) = pw β E₁ u * N u := by
      rw [mul_sum]
      exact sum_congr rfl fun d hd => hfac u hux d hd
    have hpos : 0 < ∑ d ∈ T, W (paste s u d) := by
      rw [← reindex s x u W]
      refine sum_pos' (fun c _ => potts_nn G h0 c) ⟨u, ?_, hu⟩
      exact mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
    rw [hsum] at hpos
    have hN : 0 < N u := pos_of_mul_pos_right hpos hk.le
    refine ⟨hN, fun c hc => ?_⟩
    simp only [p]
    rw [hsum, hfac u hux c hc, mul_div_mul_left _ _ hk.ne']
  obtain ⟨hNx, hpx⟩ := hlaw x hx (fun _ _ _ => rfl)
  obtain ⟨hNy, hpy⟩ := hlaw y hy (fun _ _ h => h.symm)
  have hNZ : ∀ u, N u ≤ Z := fun u =>
    sum_le_sum fun c _ => mul_le_of_le_one_left (w0 c) (a1 u c)
  let μ : Coloring n q → ℝ := fun c => a x c * a y c * w c / Z
  have hμ0 : ∀ c, 0 ≤ μ c := fun c =>
    div_nonneg (mul_nonneg (mul_nonneg (a0 _ _) (a0 _ _)) (w0 c)) hZ.le
  have hμx : ∀ c ∈ T, μ c ≤ p x c := by
    intro c hc
    rw [hpx c hc]
    refine div_le_div₀ (mul_nonneg (a0 _ _) (w0 c)) ?_ hNx (hNZ x)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (a0 _ _) (a1 _ _)) (w0 c)
  have hμy : ∀ c ∈ T, μ c ≤ p y c := by
    intro c hc
    rw [hpy c hc]
    refine div_le_div₀ (mul_nonneg (a0 _ _) (w0 c)) ?_ hNy (hNZ y)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (a0 _ _) (a1 _ _)) (w0 c)
  have hone : ∀ u, 0 < N u → (∀ c ∈ T, p u c = a u c * w c / N u) → ∑ c ∈ T, p u c = 1 := by
    intro u hu hc
    rw [sum_congr rfl hc, ← sum_div]
    exact div_self hu.ne'
  have hμsum : 1 - 2*θ ≤ ∑ c ∈ T, μ c := by
    simp only [μ]
    rw [← sum_div, le_div_iff₀ hZ]
    have h3 : ∑ c ∈ T, (w c - w c * (1 - a x c) - w c * (1 - a y c)) ≤
        ∑ c ∈ T, a x c * a y c * w c := by
      refine sum_le_sum fun c _ => ?_
      have := mul_nonneg (w0 c) (mul_nonneg (sub_nonneg.mpr (a1 x c)) (sub_nonneg.mpr (a1 y c)))
      nlinarith
    rw [sum_sub_distrib, sum_sub_distrib] at h3
    have := hdef x
    have := hdef y
    have : ∑ c ∈ T, w c = Z := rfl
    linarith
  -- Supported values of the two updates.
  have hsupp : ∀ u c, 0 < p u c → 0 < W (paste s u c) := by
    intro u c hc
    refine lt_of_le_of_ne (potts_nn G h0 _) fun h => ?_
    have h' : W (paste s u c) = 0 := h.symm
    simp only [p] at hc
    rw [h', zero_div] at hc
    exact lt_irrefl _ hc
  have hA : ∀ c ∈ T, 0 < μ c → f (paste s x c) - f (paste s y c) ≤ l * hd x y := by
    intro c hc hc0
    refine (le_abs_self _).trans ((hf _ _ (hsupp x c (hc0.trans_le (hμx c hc)))
      (hsupp y c (hc0.trans_le (hμy c hc)))).trans (mul_le_mul_of_nonneg_left ?_ hl))
    unfold hd
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      unfold paste at hi
      split_ifs at hi with his
      · exact absurd rfl hi
      · exact hi
  have hAB : ∀ c ∈ T, ∀ c' ∈ T, 0 < p x c → 0 < p y c' →
      f (paste s x c) - f (paste s y c') ≤ l * hd x y + l * 2 := by
    intro c _ c' _ hc hc'
    refine (le_abs_self _).trans ((hf _ _ (hsupp x c hc) (hsupp y c' hc')).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hl
    have h3 : (univ.filter fun i => paste s x c i ≠ paste s y c' i) ⊆
        (univ.filter fun i => x i ≠ y i) ∪ s := by
      intro i hi
      simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
      unfold paste at hi
      split_ifs at hi with his
      · exact Or.inr his
      · exact Or.inl hi
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left hs _))
    unfold hd
    exact_mod_cast h4
  have key := dual T (p x) (p y) μ (fun c => f (paste s x c)) (fun c => f (paste s y c))
    (fun c _ => hμ0 c) hμx hμy (hone x hNx hpx) (hone y hNy hpy) hA hAB
  -- Edges to discrepancies.
  have hcard : (E₃.card : ℝ) ≤ seen G x y s := by
    let U := (univ : Finset (Fin n × Fin n)).filter
      fun e => e.1 ∈ s ∧ G.Adj e.1 e.2 ∧ x e.2 ≠ y e.2
    have hU : (U.card : ℝ) = seen G x y s := by
      unfold seen
      simp only [U, ← sum_boole, nbr, sum_filter, univ_product_univ.symm, sum_product]
      rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ s)]
      rw [sum_eq_zero (s := univ.filter fun i => i ∉ s), add_zero]
      · rw [filter_mem_eq_inter, univ_inter]
        refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
        by_cases h3 : G.Adj i j <;> simp [hi, h3]
      · intro i hi
        have : i ∉ s := (mem_filter.mp hi).2
        exact sum_eq_zero fun j _ => by simp [this]
    rw [← hU]
    have : E₃.card ≤ U.card := by
      refine card_le_card_of_injOn (fun e => if e.1 ∈ s then e else (e.2, e.1)) ?_ ?_
      · intro e he
        have h3 := hsub₃ he
        simp only [edges, mem_filter, mem_univ, true_and] at h3
        have h4 := (mem_filter.mp he).2
        simp only [U, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rcases h4 with ⟨h₁, h₂, h₃⟩ | ⟨h₂, h₁, h₃⟩
        · rw [if_pos h₁]; exact ⟨h₁, h3.2, h₃⟩
        · rw [if_neg h₁]; exact ⟨h₂, h3.2.symm, h₃⟩
      · intro e he e' he' hee
        have h3 := hsub₃ he
        have h3' := hsub₃ he'
        simp only [edges, mem_filter, mem_univ, true_and] at h3 h3'
        dsimp only at hee
        split_ifs at hee with h4 h5 h5
        · exact hee
        · rw [hee] at h3; exact absurd h3.1 (not_lt.mpr h3'.1.le)
        · rw [← hee] at h3'; exact absurd h3'.1 (not_lt.mpr h3.1.le)
        · exact Prod.ext (congrArg Prod.snd hee) (congrArg Prod.fst hee)
    exact_mod_cast this
  have hθ : θ ≤ (1-β) * seen G x y s / S :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) hS.le
  rw [op_redraw W s x x f, op_redraw W s x y f]
  refine key.trans ?_
  have h5 : l * 2 * (1 - ∑ c ∈ T, μ c) ≤ l * 2 * (2 * θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : l * 2 * (2*θ) ≤ l * 2 * (2 * ((1-β) * seen G x y s / S)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem redraw_bal {W : Weight n q} (s : Finset (Fin n)) (x y : Coloring n q) :
    W x * redraw W s x y = W y * redraw W s y x := by
  unfold redraw
  by_cases h : agreeOff s x y
  · have h' : agreeOff s y x := fun i hi => (h i hi).symm
    have e : ∀ z, agreeOff s x z ↔ agreeOff s y z := fun z =>
      ⟨fun g i hi => (h' i hi).trans (g i hi), fun g i hi => (h i hi).trans (g i hi)⟩
    simp only [h, h', if_true, e]
    ring
  · have h' : ¬ agreeOff s y x := fun g => h fun i hi => (g i hi).symm
    simp [h, h']

theorem redraw_nn {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (s : Finset (Fin n))
    (x y : Coloring n q) : 0 ≤ redraw W s x y := by
  unfold redraw
  split_ifs
  · exact div_nonneg (hW y) (sum_nonneg fun z _ => by split_ifs; exacts [hW z, le_rfl])
  · exact le_rfl

theorem redraw_row {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (s : Finset (Fin n))
    {x : Coloring n q} (hx : 0 < W x) : ∑ y, redraw W s x y = 1 := by
  unfold redraw
  have e : ∀ y : Coloring n q, (if agreeOff s x y then
      W y / (∑ z, if agreeOff s x z then W z else 0) else 0) =
      (if agreeOff s x y then W y else 0) / (∑ z, if agreeOff s x z then W z else 0) := by
    intro y; split_ifs <;> simp
  simp only [e, ← sum_div]
  refine div_self (ne_of_gt (sum_pos' (fun z _ => ?_) ⟨x, mem_univ x, ?_⟩))
  · split_ifs; exacts [hW z, le_rfl]
  · rw [if_pos (show agreeOff s x x from fun _ _ => rfl)]; exact hx

theorem surplus_pos {ε β : ℝ} {d : ℕ} (hε : 0 < ε) (h : surplus ε d q β) :
    0 < (q:ℝ) - (1-β)*d ∧ (1-β)*d/((q:ℝ) - (1-β)*d) ≤ 1/ε := by
  obtain ⟨h2, h0, h1, hs⟩ := h
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h2
  have hm : 0 ≤ (1-β)*d := mul_nonneg (by linarith) (Nat.cast_nonneg d)
  have h3 : ε * ((1-β)*d) ≤ (q:ℝ) - (1-β)*d := by nlinarith
  have h4 : 0 < (q:ℝ) - (1-β)*d := by
    rcases hm.eq_or_lt with h | h
    · rw [← h]; linarith
    · exact (mul_pos hε h).trans_le h3
  refine ⟨h4, ?_⟩
  rw [div_le_div_iff₀ h4 hε]
  linarith

theorem block_model {ε β : ℝ} (hε : 0 < ε) (G : Graph n) (hs : surplus ε (degMax G) q β)
    {b : BlockLaw n} (hb : legalBlocks G b) :
    Model (pottsWeight G q β) (blockStep (pottsWeight G q β) b) (8/ε) := by
  obtain ⟨hS, hSε⟩ := surplus_pos hε hs
  obtain ⟨h2, h0, h1, hslack⟩ := hs
  obtain ⟨b0, b1, bs, bi⟩ := hb
  have hcard : ∀ s, 0 < b s → s.card ≤ 2 := by
    intro s hs
    rcases bs s hs with ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
    · simp
    · exact card_le_two
  have hW := potts_nn (q := q) G h0
  have hop : ∀ (f : Weight n q) (x : Coloring n q), op (blockStep (pottsWeight G q β) b) f x =
      ∑ s, b s * op (redraw (pottsWeight G q β) s) f x := by
    intro f x
    simp only [op, blockStep, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => by ring
  constructor
  · constructor
    · exact hW
    · refine mass_pos G (by omega) h0 fun hb0 => ?_
      subst hb0
      have hq : (2:ℝ) ≤ q := by exact_mod_cast h2
      rcases Nat.eq_zero_or_pos (degMax G) with hd | hd
      · omega
      · have : (0:ℝ) < degMax G := by exact_mod_cast hd
        have : (degMax G:ℝ) < q := by nlinarith
        exact_mod_cast this
    · exact fun x y => sum_nonneg fun s _ => mul_nonneg (b0 s) (redraw_nn hW s x y)
    · intro x hx
      unfold blockStep
      rw [sum_comm, ← b1]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum, redraw_row hW s hx, mul_one]
    · intro x y
      unfold blockStep
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_left_comm, redraw_bal, mul_left_comm]
  · intro x y _ hk
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero hk
    have hbs : 0 < b s := lt_of_le_of_ne (b0 s) (left_ne_zero_of_mul hs).symm
    have hr := right_ne_zero_of_mul hs
    have ha : agreeOff s x y := by
      by_contra hc
      exact hr (if_neg hc)
    have h3 : (univ.filter fun i => x i ≠ y i) ⊆ s := by
      intro i hi
      by_contra hc
      exact (mem_filter.mp hi).2 (ha i hc)
    unfold hd
    exact_mod_cast (card_le_card h3).trans (hcard s hbs)
  · exact marginal G
  · intro f l hl hf
    have key : ∀ x y, 0 < pottsWeight G q β x → 0 < pottsWeight G q β y →
        op (blockStep (pottsWeight G q β) b) f x - op (blockStep (pottsWeight G q β) b) f y ≤
          (1 + 8/ε/n) * l * hd x y := by
      intro x y hx hy
      set S := (q:ℝ) - (1-β)*degMax G with hSdef
      rw [hop, hop, ← sum_sub_distrib]
      -- The expected number of discrepancies seen by a block.
      have hseen : ∑ s, b s * seen G x y s ≤ 2/n * (degMax G * hd x y) := by
        calc ∑ s, b s * seen G x y s
            = ∑ i, (∑ s, if i ∈ s then b s else 0) *
                ∑ j ∈ nbr G i, if x j ≠ y j then (1:ℝ) else 0 := by
              unfold seen
              simp only [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun s _ => ?_
              rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ s),
                sum_eq_zero (s := univ.filter fun i => i ∉ s), add_zero, filter_mem_eq_inter,
                univ_inter]
              · exact sum_congr rfl fun i hi => by rw [if_pos hi]
              · intro i hi; rw [if_neg (mem_filter.mp hi).2, zero_mul]
          _ ≤ ∑ i, 2/n * ∑ j ∈ nbr G i, if x j ≠ y j then (1:ℝ) else 0 := by
              refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bi i) ?_
              exact sum_nonneg fun j _ => by split_ifs <;> norm_num
          _ = 2/n * ∑ j, (if x j ≠ y j then (1:ℝ) else 0) * (nbr G j).card := by
              rw [← mul_sum]
              congr 1
              simp only [nbr, sum_filter]
              rw [sum_comm]
              refine sum_congr rfl fun j _ => ?_
              rw [← sum_boole, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              by_cases h3 : G.Adj i j
              · simp [h3, h3.symm]
              · simp [h3, show ¬ G.Adj j i from fun h => h3 h.symm]
          _ ≤ 2/n * ∑ j, (if x j ≠ y j then (1:ℝ) else 0) * degMax G := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
              exact_mod_cast le_sup (f := fun j => (nbr G j).card) (mem_univ j)
          _ = _ := by rw [← sum_mul, ← hd_sum]; ring
      calc ∑ s, (b s * op (redraw (pottsWeight G q β) s) f x -
              b s * op (redraw (pottsWeight G q β) s) f y)
          ≤ ∑ s, b s * (l * (hd x y + 4 * ((1-β) * seen G x y s / S))) := by
            refine sum_le_sum fun s _ => ?_
            rw [← mul_sub]
            rcases (b0 s).eq_or_lt with hz | hz
            · rw [← hz, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left
                (block_lip G h0 h1 hSdef hS (hcard s hz) hl hf hx hy) hz.le
        _ = l * hd x y + l * (4*((1-β)/S)) * ∑ s, b s * seen G x y s := by
            have : ∀ s, b s * (l * (hd x y + 4 * ((1-β) * seen G x y s / S))) =
                b s * (l * hd x y) + l * (4*((1-β)/S)) * (b s * seen G x y s) :=
              fun s => by ring
            simp only [this, sum_add_distrib, ← sum_mul, ← mul_sum, b1, one_mul]
        _ ≤ l * hd x y + l * (4*((1-β)/S)) * (2/n * (degMax G * hd x y)) := by
            have : 0 ≤ (1-β)/S := div_nonneg (by linarith) hS.le
            gcongr
        _ = l * hd x y + (l * hd x y * (8/n)) * ((1-β)*degMax G/S) := by ring
        _ ≤ l * hd x y + (l * hd x y * (8/n)) * (1/ε) := by
            have : 0 ≤ l * hd x y * (8/n) := mul_nonneg (mul_nonneg hl (hd_nn x y)) (by positivity)
            gcongr
        _ = _ := by ring
    intro x y hx hy
    rw [abs_le]
    constructor
    · have := key y x hy hx
      rw [hd_comm y x] at this
      linarith
    · exact key x y hx hy

end Forest.Low
