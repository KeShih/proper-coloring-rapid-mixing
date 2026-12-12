import Endpoint.External.IslandPlan

/-! # Enough options at every choice

*Markers.* Among the names below `q`, the unused ones number `q + E - m`
and the singletons at least `m - 2E`; exceptional holders (more than
`E/2` duplicate users among their non-neighbours) number at most
`4 (1 + q/1000)`, by double counting the at most `2E` duplicate users and
their at most `q/1000 + 1` non-neighbours. Each list omits fewer than
`q/500` names, so fewer than `q/50` names are omitted by more than a
tenth of the remaining rows. Excluding `a`, `b`, the earlier markers and
temporary names (at most `2j` with `10^j ≤ m`) leaves at least `q/8`.

*Temporary names.* A non-exceptional holder has at least `2 + E/2` legal
names in `x` (`avail_card_ge`). Parking the earlier rounds introduces only
their markers and temporary names into its neighbourhood, so at most
`2j` of these are lost; excluding `a, b, c` and the earlier markers leaves
`E/2 - 3j - 1 ≥ E/8` when `E ≥ 65` and `10^j ≤ E + 1`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}

omit [Fintype V] in
/-- Parking only introduces markers and temporary names. -/
theorem fwdCfg_cases (x : V → ℕ) (R : List (Round V)) (v : V) :
    fwdCfg x R v = x v ∨ fwdCfg x R v ∈ markers R ∨ fwdCfg x R v ∈ temps R := by
  unfold fwdCfg
  split
  · rename_i r h1
    right; left
    have hr := List.mem_of_find?_eq_some h1
    simp only [markers, List.mem_map]
    exact ⟨r, hr, rfl⟩
  · split
    · rename_i r h2
      right; right
      have hr := List.mem_of_find?_eq_some h2
      have hh := List.find?_some h2
      simp only [decide_eq_true_eq] at hh
      simp only [temps, List.mem_filterMap]
      exact ⟨r, hr, by simp [hh]⟩
    · left; rfl

omit [Fintype V] [DecidableEq V] in
theorem length_markers (R : List (Round V)) : (markers R).length = R.length := by
  simp [markers]

omit [Fintype V] [DecidableEq V] in
theorem length_temps_le (R : List (Round V)) : (temps R).length ≤ R.length := by
  unfold temps
  exact List.length_filterMap_le _ _

/-! ### Numeric consequences of density -/

omit [Fintype V] [DecidableEq V] in
private theorem opt_pow_ge (n : ℕ) : 50 * n ≤ 10 ^ n + 100 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h10 : 10 ≤ 10 ^ n := by
        calc 10 = 10 ^ 1 := by norm_num
          _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      rw [pow_succ]
      omega

omit [Fintype V] [DecidableEq V] in
private theorem opt_pow_ge' (n : ℕ) : 8 * n + 1 ≤ 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

omit [DecidableEq V] in
/-- Each list omits at most `q/500` names. -/
private theorem opt_omit (hD : IslandDense G L q) (v : V) : q ≤ (L v).card + q / 500 := by
  have h1 := hD.spare v
  have h2 := hD.nondeg v
  have h3 := hD.lower
  have h4 := G.degree_lt_card_verts v
  omega

omit [DecidableEq V] in
private theorem opt_nondeg (hD : IslandDense G L q) (v : V) :
    Fintype.card V - G.degree v ≤ 1 + q / 1000 := by
  have h2 := hD.nondeg v
  omega

/-- Few exceptional sites: at most `4 (1 + q/1000)`. -/
private theorem opt_exc_card (hD : IslandDense G L q) (x : V → ℕ) :
    (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).card ≤
      4 + 4 * (q / 1000) := by
  have hcnt := exceptional_count (G := G) x
  have hdupc := card_dup_le x
  have hsum : ∑ w ∈ dup x, (Fintype.card V - G.degree w) ≤ (dup x).card * (1 + q / 1000) := by
    have := Finset.sum_le_card_nsmul (dup x) (fun w => Fintype.card V - G.degree w)
      (1 + q / 1000) (fun w _ => opt_nondeg hD w)
    simpa [smul_eq_mul] using this
  rcases Nat.eq_zero_or_pos (exc x) with h0 | hpos
  · have hempty : (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      have : (dup x \ G.neighborFinset u).card ≤ (dup x).card := card_le_card sdiff_subset
      omega
    rw [hempty]; simp
  · have h1 : exc x * (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).card
        ≤ exc x * (4 + 4 * (q / 1000)) := by
      calc _ = (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).card * exc x :=
            mul_comm _ _
        _ ≤ 2 * ∑ w ∈ dup x, (Fintype.card V - G.degree w) := hcnt
        _ ≤ 2 * ((dup x).card * (1 + q / 1000)) := by omega
        _ ≤ 2 * ((2 * exc x) * (1 + q / 1000)) := by gcongr
        _ = exc x * (4 + 4 * (q / 1000)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos

/-- A large set of eligible names below `q`: the unused names together with
the singletons whose user is not exceptional. -/
private theorem opt_elig (hD : IslandDense G L q) {x : V → ℕ} (hx : x ∈ Ω G L) :
    ∃ El : Finset ℕ, (∀ c ∈ El, c < q ∧ Eligible G x c) ∧
      2 * q ≤ 2 * El.card + Fintype.card V +
        (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).card := by
  classical
  have hprop := (mem_Ω_iff G L x).mp hx
  have hxq : ∀ v, x v < q := fun v => Finset.mem_range.mp (hD.sub v (hprop.1 v))
  refine ⟨((range q).filter fun c => mult x c = 0) ∪
      (((univ.image x).filter fun c => mult x c = 1) \
        (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).image x), ?_, ?_⟩
  · intro c hc
    rcases mem_union.mp hc with hc | hc
    · rw [mem_filter, mem_range] at hc
      exact ⟨hc.1, Or.inl hc.2⟩
    · rw [mem_sdiff, mem_filter, mem_image] at hc
      obtain ⟨⟨⟨v, -, rfl⟩, h1⟩, hne⟩ := hc
      refine ⟨hxq v, Or.inr ⟨h1, fun u hu => ?_⟩⟩
      by_contra h
      replace h := not_le.mp h
      exact hne (mem_image.mpr ⟨u, by simp [h], hu⟩)
  · have hdisj : Disjoint ((range q).filter fun c => mult x c = 0)
        (((univ.image x).filter fun c => mult x c = 1) \
          (univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).image x) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rw [mem_filter] at h1
      rw [mem_sdiff, mem_filter] at h2
      omega
    rw [card_union_of_disjoint hdisj]
    have hU := card_unused x hxq
    have hS := card_singletons x
    have hsd := le_card_sdiff
      ((univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card).image x)
      ((univ.image x).filter fun c => mult x c = 1)
    have him := card_image_le
      (s := univ.filter fun u => exc x < 2 * (dup x \ G.neighborFinset u).card) (f := x)
    omega

/-- At least `q/8` marker options while rows remain. -/
theorem optC_card (hD : IslandDense G L q) (hq : islandQ ≤ q) {x : V → ℕ} (hx : x ∈ Ω G L)
    (a b : ℕ) (s : PState V) (hrem : s.rem.Nonempty)
    (hj : 10 ^ s.done.length ≤ Fintype.card V) :
    q ≤ 8 * (optC G L q x a b s).card := by
  classical
  have hq' : 10000 ≤ q := hq
  obtain ⟨El, hEl, hElc⟩ := opt_elig hD hx
  have hX := opt_exc_card hD x
  have hInf := card_infrequent hD.sub (opt_omit hD) s.rem hrem
  have hsub : El \ insert a (insert b ((markers s.done).toFinset ∪ (temps s.done).toFinset ∪
      (range q).filter fun c => s.rem.card < 10 * (s.rem.filter fun v => c ∉ L v).card)) ⊆
      optC G L q x a b s := by
    intro c hc
    rw [mem_sdiff] at hc
    obtain ⟨hcE, hcB⟩ := hc
    obtain ⟨hcq, hcel⟩ := hEl c hcE
    simp only [mem_insert, mem_union, List.mem_toFinset, mem_filter, mem_range, not_or,
      not_and, not_lt] at hcB
    obtain ⟨hca, hcb, ⟨hcM, hcT⟩, hcI⟩ := hcB
    unfold optC
    rw [mem_filter, mem_range]
    exact ⟨hcq, hca, hcb, hcM, hcT, hcI hcq, hcel⟩
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (insert a (insert b ((markers s.done).toFinset ∪
      (temps s.done).toFinset ∪
      (range q).filter fun c => s.rem.card < 10 * (s.rem.filter fun v => c ∉ L v).card))) El
  have h3 : (insert a (insert b ((markers s.done).toFinset ∪ (temps s.done).toFinset ∪
      (range q).filter fun c => s.rem.card < 10 * (s.rem.filter fun v => c ∉ L v).card))).card
      ≤ 2 + s.done.length + s.done.length + 10 * (q / 500) := by
    refine (card_insert_le _ _).trans ?_
    have := (card_insert_le b ((markers s.done).toFinset ∪ (temps s.done).toFinset ∪
      (range q).filter fun c => s.rem.card < 10 * (s.rem.filter fun v => c ∉ L v).card))
    have h4 := card_union_le ((markers s.done).toFinset ∪ (temps s.done).toFinset)
      ((range q).filter fun c => s.rem.card < 10 * (s.rem.filter fun v => c ∉ L v).card)
    have h5 := card_union_le (markers s.done).toFinset (temps s.done).toFinset
    have h6 := List.toFinset_card_le (markers s.done)
    have h7 := List.toFinset_card_le (temps s.done)
    rw [length_markers] at h6
    have h8 := length_temps_le s.done
    omega
  have h9 := opt_pow_ge s.done.length
  have h10 := hD.upper
  omega

/-- At least `E/8` temporary names for a non-exceptional holder. -/
theorem optZ_card (hD : IslandDense G L q) {x : V → ℕ} (_hx : x ∈ Ω G L) (a b c : ℕ)
    (s : PState V) {u : V} (hu : 2 * (dup x \ G.neighborFinset u).card ≤ exc x)
    (hE : 65 ≤ exc x) (hj : 10 ^ s.done.length ≤ exc x + 1) :
    exc x ≤ 8 * (optZ G L x a b s c u).card := by
  have hsub : avail G L x u \ insert a (insert b (insert c
      ((markers s.done).toFinset ∪ (temps s.done).toFinset))) ⊆ optZ G L x a b s c u := by
    intro d hd
    rw [mem_sdiff] at hd
    obtain ⟨hdA, hdB⟩ := hd
    simp only [mem_insert, mem_union, List.mem_toFinset, not_or] at hdB
    obtain ⟨hda, hdb, hdc, hdM, hdT⟩ := hdB
    unfold avail at hdA
    rw [mem_filter] at hdA
    unfold optZ avail
    rw [mem_sdiff, mem_filter]
    refine ⟨⟨hdA.1, fun w hw => ?_⟩, ?_⟩
    · rcases fwdCfg_cases x s.done w with h | h | h
      · rw [h]; exact hdA.2 w hw
      · intro he; rw [he] at h; exact hdM h
      · intro he; rw [he] at h; exact hdT h
    · simp only [mem_insert, List.mem_toFinset, not_or]
      exact ⟨hda, hdb, hdc, hdM⟩
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (insert a (insert b (insert c
      ((markers s.done).toFinset ∪ (temps s.done).toFinset)))) (avail G L x u)
  have h3 : (insert a (insert b (insert c
      ((markers s.done).toFinset ∪ (temps s.done).toFinset)))).card
      ≤ 3 + s.done.length + s.done.length := by
    have h4 := card_insert_le a (insert b (insert c
      ((markers s.done).toFinset ∪ (temps s.done).toFinset)))
    have h5 := card_insert_le b (insert c
      ((markers s.done).toFinset ∪ (temps s.done).toFinset))
    have h6 := card_insert_le c ((markers s.done).toFinset ∪ (temps s.done).toFinset)
    have h7 := card_union_le (markers s.done).toFinset (temps s.done).toFinset
    have h8 := List.toFinset_card_le (markers s.done)
    have h9 := List.toFinset_card_le (temps s.done)
    rw [length_markers] at h8
    have h10 := length_temps_le s.done
    omega
  have h11 := avail_card_ge x hD.spare u
  have h12 := opt_pow_ge' s.done.length
  omega

end Endpoint.External
