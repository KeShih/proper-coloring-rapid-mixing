import Endpoint.External.IslandFacts
import Endpoint.External.IslandAdvice
import Endpoint.External.IslandPlanRun

/-! # Decoding a visited state

At time `t` of the marker path of plan `π` of a large inversion `e`, the
advice `advOf e π t` records the active rounds' markers and holders and
`(a, b, r, E)`. The changed set is the component of `r` among the sites
carrying `a`, `b` or an active marker (`St_on_T`, `St_closed`,
`component_unique`). The source is the visited state off `T`, except at
active holders, which carry their markers; on `T` it is the
two-colouring with `a` at `r` (`twoColour_unique`). The temporary names
of active holders are read from the state (`St_holder`). Hence the state
and the advice determine the inversion and the choices of the active
rounds (`decode`). The advice is admissible at the state (`advOf_mem`),
and the probability of those choices is at most the advice bound
(`wt_prefOf_le`).
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ} [Nonempty V]

/-- The state at time `t` of the marker path of plan `π`. -/
noncomputable def stOf (L : V → Finset ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) (t : ℕ) :
    V → ℕ :=
  St' e.1 (nameA e) (nameB e) (clsB e) (roundsOf L e π) t

/-- The marker path of a plan. -/
noncomputable def mpathOf (L : V → Finset ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) :
    List (V → ℕ) :=
  mpath e.1 (nameA e) (nameB e) (clsB e) (roundsOf L e π)

/-- Number of active rounds at time `t`. -/
def nact (R : List (Round V)) (t : ℕ) : ℕ :=
  active R.length (t / (Fintype.card V + 1)) (t % (Fintype.card V + 1))

/-- The advice recorded at time `t`. -/
noncomputable def advOf (L : V → Finset ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) (t : ℕ) :
    Adv V :=
  ⟨nact (roundsOf L e π) t,
    ((nameA e, nameB e, root e, exc e.1), fun j =>
      (((roundsOf L e π).getD j default).c, ((roundsOf L e π).getD j default).hold))⟩

/-- The choices of the active rounds. -/
noncomputable def prefOf (L : V → Finset ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) (t : ℕ) :
    List ℕ :=
  ((roundsOf L e π).take (nact (roundsOf L e π) t)).flatMap Round.choices

theorem mem_mpathOf {e : (V → ℕ) × (V → ℕ)} {π : List ℕ} {y : V → ℕ} :
    y ∈ mpathOf L e π ↔ ∃ t ≤ horizon (roundsOf L e π), stOf L e π t = y :=
  mem_mpath

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem decode_take_flatMap (P : List ℕ) (R : List (Round V)) (n : ℕ)
    (h : P = R.flatMap Round.choices) :
    P.take ((R.take n).flatMap Round.choices).length = (R.take n).flatMap Round.choices := by
  have h2 : R.flatMap Round.choices =
      (R.take n).flatMap Round.choices ++ (R.drop n).flatMap Round.choices := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h, h2, List.take_left]


omit [DecidableEq V] [Nonempty V] in
private theorem decode_M_le {R : List (Round V)} {t : ℕ} (ht : t ≤ horizon R) :
    t / (Fintype.card V + 1) ≤ 2 * R.length + 1 :=
  Nat.div_le_of_le_mul (by unfold horizon at ht; rw [mul_comm]; exact ht)

omit [DecidableEq V] [Nonempty V] in
private theorem decode_s_le (t : ℕ) : t % (Fintype.card V + 1) ≤ Fintype.card V :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem decode_getD_mem {R : List (Round V)} {j : ℕ} (hj : j < R.length) :
    R.getD j default ∈ R := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

omit [DecidableEq V] [Nonempty V] in
private theorem decode_mem_advSet {y : V → ℕ} {n a b E : ℕ} {r : V} {f : Fin n → ℕ × Option V}
    (hn : n ≤ Fintype.card V) (hg : 10 ^ (n - 1) ≤ Fintype.card V) (ha : a < q) (hb : b < q)
    (hE : 65 ≤ E) (hEm : E ≤ Fintype.card V) (hy : exc y ≤ 4 * E)
    (hf : ∀ j : Fin n, ((j : ℕ) + 1 < n → (f j).1 ∈ mult2 y) ∧ (f j).1 < q) :
    (⟨n, ((a, b, r, E), f)⟩ : Adv V) ∈ advSet q y := by
  unfold advSet
  simp only [mem_sigma, mem_filter, mem_range, mem_product, mem_univ, and_true,
    Fintype.mem_piFinset]
  refine ⟨⟨by omega, hg⟩, ⟨ha, hb, trivial, by omega, hE, hy⟩, fun j => ?_⟩
  split_ifs with h
  · exact (hf j).1 h
  · exact mem_range.mpr (hf j).2


private theorem decode_adv_aux (hD : IslandDense G L q) {e : (V → ℕ) × (V → ℕ)} (he : e ∈ Inv G L)
    (hl : Large e) {R : List (Round V)}
    (hR : GoodRounds G L q e.1 (nameA e) (nameB e) (clsA e) R) {M s : ℕ}
    (hM : M ≤ 2 * R.length + 1) (hs : s ≤ Fintype.card V) :
    (⟨active R.length M s, ((nameA e, nameB e, root e, exc e.1),
      fun j : Fin (active R.length M s) => ((R.getD j default).c, (R.getD j default).hold))⟩ :
        Adv V) ∈ advSet q (St e.1 (nameA e) (nameB e) (clsB e) R M s) := by
  set y := St e.1 (nameA e) (nameB e) (clsB e) R M s with hy
  set n := active R.length M s with hn
  have hnl : n ≤ R.length := active_le _ _ _
  have hlA : R.length ≤ (clsA e).card := hR.len
  have hAm : (clsA e).card ≤ Fintype.card V := card_le_univ _
  have hroot := root_mem he
  have hprop := inv_proper (x := e.1) (x' := e.2) he
  have hLq : ∀ v (c : ℕ), c ∈ L v → c < q := fun v c hc => mem_range.mp (hD.sub v hc)
  have ha : nameA e < q := hLq _ _ (((mem_Ω_iff G L _).mp hprop.1).1 (root e))
  have hb : nameB e < q := hLq _ _ (((mem_Ω_iff G L _).mp hprop.2).1 (root e))
  have hT := inv_card_le he hroot
  have hlarge : 67 ≤ (changed univ e.1 e.2).card := hl
  have hexc : exc e.1 = Fintype.card V - (univ.image e.1).card := rfl
  have hA1 : (clsA e).card ≤ exc e.1 + 1 := by
    refine le_trans (card_le_card ?_) (mult_le_exc e.1 (nameA e))
    exact filter_subset_filter _ (subset_univ _)
  -- the sites where `y` differs from `e.1`
  set H : Finset V := (range n).biUnion fun j => ((R.getD j default).hold).toFinset with hH
  have hHc : H.card ≤ n := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
    rw [Option.card_toFinset]
    cases (R.getD j default).hold <;> simp
  have hdiff : (univ.filter fun v => e.1 v ≠ y v) ⊆ changed univ e.1 e.2 ∪ H := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    by_contra hc
    simp only [hH, mem_union, mem_biUnion, mem_range, Option.mem_toFinset, not_or, not_exists,
      not_and] at hc
    exact hv (St_off_T hD he hR hM hs hc.1 fun j hj h => hc.2 j hj (Option.mem_def.mpr h)).symm
  have hdc := (card_le_card hdiff).trans (card_union_le _ _)
  have hey := exc_le_of_agree e.1 y
  refine decode_mem_advSet (by omega) ?_ ha hb (by omega) (by omega) (by omega) fun j => ⟨?_, ?_⟩
  · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hR.geom.trans hAm)
  · intro hj
    rw [mem_mult2]
    refine le_trans (hR.big j (by omega)) (card_le_card ?_)
    intro v hv
    simp only [mem_filter, mem_univ, true_and]
    exact St_parked hD he hR hM hs hj hv
  · exact hR.c_lt _ (decode_getD_mem (by omega))


omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem decode_choices_eq {r₁ r₂ : Round V} (hc : r₁.c = r₂.c) (hh : r₁.hold = r₂.hold)
    (hz : ∀ u, r₁.hold = some u → r₁.z = r₂.z) : r₁.choices = r₂.choices := by
  obtain ⟨c₁, g₁, h₁, z₁⟩ := r₁
  obtain ⟨c₂, g₂, h₂, z₂⟩ := r₂
  simp only at hc hh hz
  subst hc hh
  cases h₁ with
  | none => rfl
  | some u => simp [Round.choices, hz u rfl]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem decode_flatMap_take {R₁ R₂ : List (Round V)} {n : ℕ} (h₁ : n ≤ R₁.length)
    (h₂ : n ≤ R₂.length)
    (h : ∀ j < n, (R₁.getD j default).choices = (R₂.getD j default).choices) :
    (R₁.take n).flatMap Round.choices = (R₂.take n).flatMap Round.choices := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take]
    omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_take] at hi1
    have hi : i < n := by omega
    have := h i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    simpa only [List.getElem_map, List.getElem_take] using this


private theorem decode_aux (hD : IslandDense G L q) {e₁ e₂ : (V → ℕ) × (V → ℕ)}
    (he₁ : e₁ ∈ Inv G L) (he₂ : e₂ ∈ Inv G L) {R₁ R₂ : List (Round V)}
    (hR₁ : GoodRounds G L q e₁.1 (nameA e₁) (nameB e₁) (clsA e₁) R₁)
    (hR₂ : GoodRounds G L q e₂.1 (nameA e₂) (nameB e₂) (clsA e₂) R₂)
    {M₁ s₁ M₂ s₂ : ℕ} (hM₁ : M₁ ≤ 2 * R₁.length + 1) (hs₁ : s₁ ≤ Fintype.card V)
    (hM₂ : M₂ ≤ 2 * R₂.length + 1) (hs₂ : s₂ ≤ Fintype.card V)
    (hy : St e₁.1 (nameA e₁) (nameB e₁) (clsB e₁) R₁ M₁ s₁ =
      St e₂.1 (nameA e₂) (nameB e₂) (clsB e₂) R₂ M₂ s₂)
    (hn : active R₁.length M₁ s₁ = active R₂.length M₂ s₂)
    (ha : nameA e₁ = nameA e₂) (hb : nameB e₁ = nameB e₂) (hr : root e₁ = root e₂)
    (hc : ∀ j < active R₁.length M₁ s₁, (R₁.getD j default).c = (R₂.getD j default).c)
    (hh : ∀ j < active R₁.length M₁ s₁,
      (R₁.getD j default).hold = (R₂.getD j default).hold) :
    e₁ = e₂ ∧ (R₁.take (active R₁.length M₁ s₁)).flatMap Round.choices =
      (R₂.take (active R₂.length M₂ s₂)).flatMap Round.choices := by
  set y₁ := St e₁.1 (nameA e₁) (nameB e₁) (clsB e₁) R₁ M₁ s₁ with hy₁
  set y₂ := St e₂.1 (nameA e₂) (nameB e₂) (clsB e₂) R₂ M₂ s₂ with hy₂
  set n := active R₁.length M₁ s₁ with hn₁
  have hnl₁ : n ≤ R₁.length := active_le _ _ _
  have hnl₂ : active R₂.length M₂ s₂ ≤ R₂.length := active_le _ _ _
  have hr₁ : root e₁ ∈ changed univ e₁.1 e₁.2 := root_mem he₁
  have hr₂ : root e₁ ∈ changed univ e₂.1 e₂.2 := hr ▸ root_mem he₂
  set P : Finset ℕ := insert (nameA e₁) (insert (nameB e₁)
    ((range n).image fun j => (R₁.getD j default).c)) with hP
  have hP1 : ∀ c, c ∈ P ↔ c = nameA e₁ ∨ c = nameB e₁ ∨ ∃ j < n, (R₁.getD j default).c = c := by
    intro c
    simp only [hP, mem_insert, mem_image, mem_range]
  have hTT : changed univ e₁.1 e₁.2 = changed univ e₂.1 e₂.2 := by
    refine component_unique (P := P) (y := y₁) hr₁ hr₂ (inv_connected he₁) (inv_connected he₂)
      ?_ ?_ ?_ ?_
    · intro v hv
      rw [hP1]
      rcases St_on_T hD he₁ hR₁ hM₁ hs₁ hv with h | h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, h.symm⟩)
    · intro v hv
      rw [hP1, hy]
      rcases St_on_T hD he₂ hR₂ hM₂ hs₂ hv with h | h | ⟨j, hj, h⟩
      · exact Or.inl (h.trans ha.symm)
      · exact Or.inr (Or.inl (h.trans hb.symm))
      · exact Or.inr (Or.inr ⟨j, by omega, (hc j (by omega)).trans h.symm⟩)
    · intro v hv w hw hvw
      rw [hP1]
      obtain ⟨h1, h2, h3⟩ := St_closed hD he₁ hR₁ hM₁ hs₁ hv hw hvw
      rintro (h | h | ⟨j, hj, h⟩)
      · exact h1 h
      · exact h2 h
      · exact h3 j hj h.symm
    · intro v hv w hw hvw
      rw [hP1, hy]
      obtain ⟨h1, h2, h3⟩ := St_closed hD he₂ hR₂ hM₂ hs₂ hv hw hvw
      rintro (h | h | ⟨j, hj, h⟩)
      · exact h1 (h.trans ha)
      · exact h2 (h.trans hb)
      · exact h3 j (by omega) (h.symm.trans (hc j hj))
  have hx : e₁.1 = e₂.1 := by
    funext v
    by_cases hv : v ∈ changed univ e₁.1 e₁.2
    · refine twoColour_unique (inv_connected he₁) (a := nameA e₁) (b := nameB e₁)
        ?_ ?_ ?_ ?_ hr₁ ?_ v hv
      · intro w hw
        rcases inv_swap he₁ hr₁ hw with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      · intro w hw
        rw [hTT] at hw
        rcases inv_swap he₂ (root_mem he₂) hw with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl (h.trans ha.symm)
        · exact Or.inr (h.trans hb.symm)
      · intro u _ w _ huw
        exact ((mem_Ω_iff G L _).mp (inv_proper he₁).1).2 u w huw
      · intro u _ w _ huw
        exact ((mem_Ω_iff G L _).mp (inv_proper he₂).1).2 u w huw
      · show nameA e₁ = e₂.1 (root e₁)
        rw [ha, hr]
        rfl
    · have hv₂ : v ∉ changed univ e₂.1 e₂.2 := hTT ▸ hv
      by_cases hhv : ∃ j < n, (R₁.getD j default).hold = some v
      · obtain ⟨j, hj, hu⟩ := hhv
        have h1 := (hR₁.hold_some _ (decode_getD_mem (by omega)) v hu).1
        have h2 := (hR₂.hold_some _ (decode_getD_mem (by omega)) v ((hh j hj).symm.trans hu)).1
        rw [h1, h2, hc j hj]
      · push Not at hhv
        have h1 := St_off_T hD he₁ hR₁ hM₁ hs₁ hv hhv
        have h2 := St_off_T hD he₂ hR₂ hM₂ hs₂ hv₂ fun j hj => by
          rw [← hh j (by omega)]
          exact hhv j (by omega)
        rw [← h1, ← h2]
        exact congrFun hy v
  have hx' : e₁.2 = e₂.2 := by
    funext v
    have hab : e₁.1 (root e₁) ≠ e₁.2 (root e₁) := inv_ne hr₁
    have ha' : e₁.1 (root e₁) = e₂.1 (root e₂) := ha
    have hb' : e₁.2 (root e₁) = e₂.2 (root e₂) := hb
    have hxv : e₁.1 v = e₂.1 v := congrFun hx v
    by_cases hv : v ∈ changed univ e₁.1 e₁.2
    · have hv₂ : v ∈ changed univ e₂.1 e₂.2 := hTT ▸ hv
      rcases inv_swap he₁ hr₁ hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases inv_swap he₂ (root_mem he₂) hv₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · have hv₂ : v ∉ changed univ e₂.1 e₂.2 := hTT ▸ hv
      rw [← inv_agree hv, ← inv_agree hv₂]
      exact hxv
  refine ⟨Prod.ext hx hx', ?_⟩
  rw [← hn]
  refine decode_flatMap_take hnl₁ (by omega) fun j hj =>
    decode_choices_eq (hc j hj) (hh j hj) fun u hu => ?_
  have h1 := St_holder hD he₁ hR₁ hM₁ hs₁ hj hu
  have h2 := St_holder hD he₂ hR₂ hM₂ hs₂ (by omega) ((hh j hj).symm.trans hu)
  rw [← h1, ← h2]
  exact congrFun hy u

section Plan

variable (hD : IslandDense G L q) (hq : islandQ ≤ q) {e : (V → ℕ) × (V → ℕ)}
  (he : e ∈ Inv G L) (hl : Large e) {π : List ℕ} (hπ : π ∈ plansOf G L q e)
include hD hq he hl hπ

/-- The choices of the active rounds are a prefix of the plan. -/
theorem take_prefOf (t : ℕ) : π.take (prefOf L e π t).length = prefOf L e π t :=
  decode_take_flatMap π _ _ (plan_good hD hq he hl hπ).2

/-- The recorded advice is admissible at the visited state. -/
theorem advOf_mem {t : ℕ} (ht : t ≤ horizon (roundsOf L e π)) :
    advOf L e π t ∈ advSet q (stOf L e π t) :=
  decode_adv_aux hD he hl (plan_good hD hq he hl hπ).1 (decode_M_le ht) (decode_s_le t)

/-- The probability of the active rounds' choices is at most the advice bound. -/
theorem wt_prefOf_le (t : ℕ) : wtOf G L q e (prefOf L e π t) ≤ bnd q (advOf L e π t) := by
  refine (plan_prefix hD hq he hl hπ (nact (roundsOf L e π) t) (active_le _ _ _)).trans
    (le_of_eq ?_)
  exact (Fin.prod_univ_eq_prod_range (fun j => (8 : ℝ) / q *
    (if ((roundsOf L e π).getD j default).hold.isSome then 8 / (exc e.1 : ℝ) else 1)) _).symm

end Plan

/-- The state and the advice determine the inversion and the choices of the
active rounds. -/
theorem decode (hD : IslandDense G L q) (hq : islandQ ≤ q)
    {e₁ e₂ : (V → ℕ) × (V → ℕ)} (he₁ : e₁ ∈ Inv G L) (he₂ : e₂ ∈ Inv G L)
    (hl₁ : Large e₁) (hl₂ : Large e₂) {π₁ π₂ : List ℕ}
    (hπ₁ : π₁ ∈ plansOf G L q e₁) (hπ₂ : π₂ ∈ plansOf G L q e₂) {t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ horizon (roundsOf L e₁ π₁)) (ht₂ : t₂ ≤ horizon (roundsOf L e₂ π₂))
    (hy : stOf L e₁ π₁ t₁ = stOf L e₂ π₂ t₂) (hα : advOf L e₁ π₁ t₁ = advOf L e₂ π₂ t₂) :
    e₁ = e₂ ∧ prefOf L e₁ π₁ t₁ = prefOf L e₂ π₂ t₂ := by
  obtain ⟨hR₁, -⟩ := plan_good hD hq he₁ hl₁ hπ₁
  obtain ⟨hR₂, -⟩ := plan_good hD hq he₂ hl₂ hπ₂
  have hn : nact (roundsOf L e₁ π₁) t₁ = nact (roundsOf L e₂ π₂) t₂ := congrArg Sigma.fst hα
  have h4 := congrArg (fun α : Adv V => α.2.1) hα
  simp only [advOf, Prod.mk.injEq] at h4
  obtain ⟨ha, hb, hr, -⟩ := h4
  have hf := congrArg (fun α : Adv V => fun j : ℕ =>
    if h : j < α.1 then α.2.2 ⟨j, h⟩ else ((0 : ℕ), (none : Option V))) hα
  have hcj : ∀ j < nact (roundsOf L e₁ π₁) t₁,
      ((roundsOf L e₁ π₁).getD j default).c = ((roundsOf L e₂ π₂).getD j default).c ∧
        ((roundsOf L e₁ π₁).getD j default).hold = ((roundsOf L e₂ π₂).getD j default).hold := by
    intro j hj
    have h := congrFun hf j
    rw [dif_pos (show j < (advOf L e₁ π₁ t₁).1 from hj),
      dif_pos (show j < (advOf L e₂ π₂ t₂).1 from (hn ▸ hj : j < nact (roundsOf L e₂ π₂) t₂))]
      at h
    exact Prod.ext_iff.mp h
  exact decode_aux hD he₁ he₂ hR₁ hR₂ (decode_M_le ht₁) (decode_s_le t₁) (decode_M_le ht₂)
    (decode_s_le t₂) hy hn ha hb hr (fun j hj => (hcj j hj).1) (fun j hj => (hcj j hj).2)

end Endpoint.External
