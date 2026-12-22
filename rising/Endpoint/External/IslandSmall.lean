import Endpoint.External.IslandBrute

/-! # Small inversions

Every inversion gets its brute-force route inside its changed set. For
inversions changing at most `K` sites a visited state `y`, the changed set
`T`, the two names `a, b` read at one changed site and the binary labels
on `T` recover the inversion, since both ends agree with `y` off `T`
and every changed site interchanges `a` and `b`. Repeated visits cost at
most the route length `2 ^ K`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}

/-- At most `(m + 1) ^ K` sets of at most `K` sites. -/
private theorem small_card_subsets (K : ℕ) :
    ((univ : Finset V).powerset.filter (fun T => T.card ≤ K)).card ≤
      (Fintype.card V + 1) ^ K := by
  induction K with
  | zero =>
    have h : (univ : Finset V).powerset.filter (fun T => T.card ≤ 0) ⊆ {∅} := by
      intro T hT
      rw [mem_filter] at hT
      rw [mem_singleton]
      exact card_eq_zero.mp (Nat.le_zero.mp hT.2)
    simpa using card_le_card h
  | succ K ih =>
    have hsub : (univ : Finset V).powerset.filter (fun T => T.card ≤ K + 1) ⊆
        (((univ : Finset V).powerset.filter (fun T => T.card ≤ K)) ×ˢ
          (univ : Finset (Option V))).image
          (fun p => p.2.elim p.1 (fun v => insert v p.1)) := by
      intro T hT
      rw [mem_filter] at hT
      rw [mem_image]
      rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
      · exact ⟨(∅, none), by simp, by simp [h]⟩
      · refine ⟨(T.erase v, some v), ?_, ?_⟩
        · have := card_erase_of_mem hv
          simp only [mem_product, mem_filter, mem_powerset, subset_univ, true_and, mem_univ,
            and_true]
          omega
        · simp [insert_erase hv]
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = ((univ : Finset V).powerset.filter (fun T => T.card ≤ K)).card *
            (Fintype.card V + 1) := by
          rw [card_product, card_univ, Fintype.card_option]
      _ ≤ (Fintype.card V + 1) ^ K * (Fintype.card V + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

omit [DecidableEq V] in
private theorem small_agree (e : (V → ℕ) × (V → ℕ)) :
    ∀ v ∉ changed univ e.1 e.2, e.1 v = e.2 v := by
  intro v hv
  by_contra h
  exact hv (mem_filter.mpr ⟨mem_univ v, h⟩)

omit [DecidableEq V] in
private theorem small_mem_changed {x y : V → ℕ} {v : V} :
    v ∈ changed univ x y ↔ x v ≠ y v := by
  simp [changed]

/-- The brute-force route of an inversion inside its changed set. -/
private noncomputable def small_path (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    (e : (V → ℕ) × (V → ℕ)) : List (V → ℕ) :=
  if he : e.1 ∈ Ω G L ∧ e.2 ∈ Ω G L then
    Classical.choose (brute_route hL (changed univ e.1 e.2) he.1 he.2 (small_agree e))
  else [e.1]

private theorem small_path_spec (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    {e : (V → ℕ) × (V → ℕ)} (he : e.1 ∈ Ω G L ∧ e.2 ∈ Ω G L) :
    IsRoute G L e.1 e.2 (small_path hL e) ∧
      (small_path hL e).length ≤ 2 ^ (changed univ e.1 e.2).card ∧
      ∀ y ∈ small_path hL e, ∀ v ∉ changed univ e.1 e.2, y v = e.1 v := by
  rw [small_path, dif_pos he]
  exact Classical.choose_spec
    (brute_route hL (changed univ e.1 e.2) he.1 he.2 (small_agree e))

/-- The two names read at one changed site. -/
private noncomputable def small_ab (e : (V → ℕ) × (V → ℕ)) : ℕ × ℕ :=
  if h : (changed univ e.1 e.2).Nonempty then (e.1 h.choose, e.2 h.choose) else (0, 0)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem small_ab_spec {e : (V → ℕ) × (V → ℕ)} (he : TreeFlip G univ e.1 e.2) {v : V}
    (hv : v ∈ changed univ e.1 e.2) :
    (small_ab e).1 ≠ (small_ab e).2 ∧
      ((e.1 v = (small_ab e).1 ∧ e.2 v = (small_ab e).2) ∨
        (e.1 v = (small_ab e).2 ∧ e.2 v = (small_ab e).1)) := by
  have hT : (changed univ e.1 e.2).Nonempty := ⟨v, hv⟩
  have hr := hT.choose_spec
  rw [small_ab, dif_pos hT]
  exact ⟨(small_mem_changed (x := e.1) (y := e.2)).mp hr, he.2 _ hr v hv⟩

private theorem small_ab_mem {q : ℕ} (hq : ∀ v, L v ⊆ range q) {e : (V → ℕ) × (V → ℕ)}
    (he : e ∈ Inv G L) :
    (small_ab e).1 ∈ range q ∧ (small_ab e).2 ∈ range q := by
  obtain ⟨⟨h1, h2⟩, hf⟩ := mem_Inv.mp he
  have hT : (changed univ e.1 e.2).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hf.1.connected.nonempty
    exact ⟨v, hv⟩
  rw [small_ab, dif_pos hT]
  exact ⟨hq _ (((mem_Ω_iff G L _).mp h1).1 _), hq _ (((mem_Ω_iff G L _).mp h2).1 _)⟩

/-- The code of an inversion seen from a state it visits. -/
private noncomputable def small_code (e : (V → ℕ) × (V → ℕ)) :
    (Σ _ : Finset V, Finset V) × ℕ × ℕ :=
  (⟨changed univ e.1 e.2, (changed univ e.1 e.2).filter (fun v => e.1 v = (small_ab e).1)⟩,
    small_ab e)


/-- The inversions with at most `K` changed sites agreeing with `y` off their
changed sets number at most `(m + 1) ^ K * q ^ 2 * 2 ^ K`. -/
private theorem small_card_fiber {q : ℕ} (hq : ∀ v, L v ⊆ range q) (K : ℕ) (y : V → ℕ)
    (F : Finset ((V → ℕ) × (V → ℕ)))
    (hF : ∀ e ∈ F, e ∈ Inv G L ∧ (changed univ e.1 e.2).card ≤ K ∧
      ∀ v ∉ changed univ e.1 e.2, e.1 v = y v) :
    F.card ≤ (Fintype.card V + 1) ^ K * q ^ 2 * 2 ^ K := by
  set A := (univ : Finset V).powerset.filter (fun T => T.card ≤ K) with hA
  let t : Finset ((Σ _ : Finset V, Finset V) × ℕ × ℕ) :=
    (A.sigma (fun T => T.powerset)) ×ˢ (range q ×ˢ range q)
  have hmaps : Set.MapsTo (small_code (V := V)) ↑F ↑t := by
    intro e he
    rw [mem_coe] at he
    obtain ⟨hI, hK, -⟩ := hF e he
    obtain ⟨ha, hb⟩ := small_ab_mem hq hI
    rw [mem_coe, mem_product, mem_sigma, mem_product]
    exact ⟨⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hK⟩,
      mem_powerset.mpr (filter_subset _ _)⟩, ha, hb⟩
  have hinj : Set.InjOn (small_code (V := V)) ↑F := by
    intro e he e' he' hc
    rw [mem_coe] at he he'
    obtain ⟨hI, -, hy⟩ := hF e he
    obtain ⟨hI', -, hy'⟩ := hF e' he'
    have hf := (mem_Inv.mp hI).2
    have hf' := (mem_Inv.mp hI').2
    simp only [small_code, Prod.mk.injEq, Sigma.mk.inj_iff] at hc
    obtain ⟨⟨hT, hTb⟩, hab⟩ := hc
    have hTb' := eq_of_heq hTb
    have key : ∀ v, e.1 v = e'.1 v ∧ e.2 v = e'.2 v := by
      intro v
      by_cases hv : v ∈ changed univ e.1 e.2
      · have hv' : v ∈ changed univ e'.1 e'.2 := by rw [← hT]; exact hv
        obtain ⟨hne, h⟩ := small_ab_spec hf hv
        obtain ⟨-, h'⟩ := small_ab_spec hf' hv'
        rw [← hab] at h'
        have m1 : e.1 v = (small_ab e).1 → e'.1 v = (small_ab e).1 := by
          intro h1
          have hm : v ∈ (changed univ e.1 e.2).filter (fun v => e.1 v = (small_ab e).1) :=
            mem_filter.mpr ⟨hv, h1⟩
          rw [hTb', mem_filter, ← hab] at hm
          exact hm.2
        have m2 : e'.1 v = (small_ab e).1 → e.1 v = (small_ab e).1 := by
          intro h1
          have hm : v ∈ (changed univ e'.1 e'.2).filter (fun v => e'.1 v = (small_ab e').1) :=
            mem_filter.mpr ⟨hv', hab ▸ h1⟩
          rw [← hTb', mem_filter] at hm
          exact hm.2
        omega
      · have hv' : v ∉ changed univ e'.1 e'.2 := by rw [← hT]; exact hv
        have h1 := hy v hv
        have h2 := small_agree e v hv
        have h1' := hy' v hv'
        have h2' := small_agree e' v hv'
        omega
    exact Prod.ext (funext fun v => (key v).1) (funext fun v => (key v).2)
  have hsum : ∑ T ∈ A, 2 ^ T.card ≤ A.card * 2 ^ K :=
    (sum_le_card_nsmul _ _ _ fun T hT =>
      Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hT).2).trans_eq (smul_eq_mul _ _)
  calc F.card ≤ _ := card_le_card_of_injOn small_code hmaps hinj
    _ = (∑ T ∈ A, 2 ^ T.card) * (q * q) := by
        rw [card_product, card_sigma, card_product, card_range]
        simp only [card_powerset]
    _ ≤ (A.card * 2 ^ K) * (q * q) := Nat.mul_le_mul_right _ hsum
    _ ≤ ((Fintype.card V + 1) ^ K * 2 ^ K) * (q * q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (small_card_subsets K))
    _ = _ := by ring

theorem small_routes (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {q : ℕ}
    (hq : ∀ v, L v ⊆ range q) (K : ℕ) :
    ∃ path : (V → ℕ) × (V → ℕ) → List (V → ℕ),
      (∀ e ∈ Inv G L, IsRoute G L e.1 e.2 (path e) ∧
        (path e).length ≤ 2 ^ (changed univ e.1 e.2).card) ∧
      ∀ y : V → ℕ, ∑ e ∈ (Inv G L).filter (fun e => (changed univ e.1 e.2).card ≤ K),
        ((path e).count y : ℝ) ≤
          2 ^ K * (((Fintype.card V : ℝ) + 1) ^ K * (q : ℝ) ^ 2 * 2 ^ K) := by
  refine ⟨small_path hL, fun e he => ?_, fun y => ?_⟩
  · have h := small_path_spec hL (mem_Inv.mp he).1
    exact ⟨h.1, h.2.1⟩
  · set F := (Inv G L).filter (fun e => (changed univ e.1 e.2).card ≤ K) with hF
    have hpt : ∀ e ∈ F, ((small_path hL e).count y : ℝ) ≤
        if y ∈ small_path hL e then (2 : ℝ) ^ K else 0 := by
      intro e he
      obtain ⟨hI, hK⟩ := mem_filter.mp he
      have h := small_path_spec hL (mem_Inv.mp hI).1
      split_ifs with hy
      · have h1 : (small_path hL e).count y ≤ 2 ^ K :=
          List.count_le_length.trans (h.2.1.trans (Nat.pow_le_pow_right (by norm_num) hK))
        exact_mod_cast h1
      · rw [List.count_eq_zero.mpr hy]
        simp
    have hcard := small_card_fiber hq K y (F.filter (fun e => y ∈ small_path hL e)) (by
      intro e he
      obtain ⟨he, hy⟩ := mem_filter.mp he
      obtain ⟨hI, hK⟩ := mem_filter.mp he
      exact ⟨hI, hK, fun v hv => ((small_path_spec hL (mem_Inv.mp hI).1).2.2 y hy v hv).symm⟩)
    calc _ ≤ ∑ e ∈ F, (if y ∈ small_path hL e then (2 : ℝ) ^ K else 0) := sum_le_sum hpt
      _ = ((F.filter (fun e => y ∈ small_path hL e)).card : ℝ) * 2 ^ K := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (((Fintype.card V + 1) ^ K * q ^ 2 * 2 ^ K : ℕ) : ℝ) * 2 ^ K := by
          gcongr
      _ = _ := by push_cast; ring

end Endpoint.External
