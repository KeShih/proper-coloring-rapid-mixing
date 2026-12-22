import Endpoint.KeyBridge

/-! # `route:visits` for the canonical routes of one exploration

Fix the exploration `E` (pair, `J_exc`), the mark `j`, a time `τ` and a visited
colouring `y`. For a finite family `src` of sources, all good (`SrcOK`) in the
regime `Regime E K L`, the label sequences realised at `y` at time `τ` on the first
half (`firstLabels`, the records of `RouteFamily.firstRecords`) and on the second
half (`secondLabels`, those of `secondRecords`) have total factor at most
`Mtag E K L = Mkey · e^{B} (L + 1) 64^L` each, with

* `Mkey = (6 C₅)^L e^{(8 (1 + 2 λ_∂/a)/a + 16/a) L}`: flags, `T` and the tracked
  sites (`3^W`), the labels of the users (`2^W`), the subsets of `V_H` and `V_1`
  (`(1 + 4/A)^{|V_H| + |V_1|}` with `|V_H| ≤ (1 + 2λ_∂/a) q W` by `explore:leaves`
  and `|V_1| ≤ 2 m q`); `keyBox_sum`;
* `e^{B} (L + 1) 64^L` the replay of the successful stages (`replay_bound` with
  the potential bound `pot_le`).

The label sequences inject into the records (`first_determined`,
`second_determined`) with dominating weights (`factor_first`, `factor_second`):
`first_sum`, `second_sum`. All constants are independent of `n`, `q`, `J`, `K_0`:
`Mtag E K L ≤ e^{C L}`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The factor of the record box. -/
def Mkey (E : Explorer G q) (K : Constants) (L : ℕ) : ℝ :=
  (C5 E K.af * 6) ^ L * Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L)

/-- The bound of `route:visits` for one exploration and one half. -/
def Mtag (E : Explorer G q) (K : Constants) (L : ℕ) : ℝ :=
  Mkey E K L * Real.exp (Bpot E K L) * ((L + 1) * 64 ^ L)

variable (E : Explorer G q) (K : Constants) (j : W)

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

/-- The label sequences of first-half visits of `y` at time `τ`. -/
def firstLabels (src : Finset (Source W)) (τ : ℕ) (y : W → ℕ) : Finset (List (Label W)) :=
  src.biUnion fun s => (((Sof s).chain.runs 0 τ (Sof s).init).filter
    fun l => ((Sof s).at' l τ).1 = y).image (labelList (Sof s).label (Sof s).init)

/-- The records of second-half visits of `y` at time `τ`: labels, tracked sites, pair. -/
def secondLabels (src : Finset (Source W)) (τ : ℕ) (y : W → ℕ) :
    Finset (List (Label W) × Finset W × ℕ × ℕ) :=
  src.biUnion fun s => (((Sof s).chain.runs 0 τ (Sof s).init).filter
    fun l => (Sof s).nB ≤ τ ∧ (Sof s).secondAt l τ = y).image
      fun l => (labelList (Sof s).label (Sof s).init l, (Sof s).trackedAt l τ, (Sof s).a, (Sof s).b)

open scoped Classical in
/-- The sources visiting `y` at time `τ` (first or second half). -/
def visitors (src : Finset (Source W)) (τ : ℕ) (y : W → ℕ) : Finset (W → ℕ) :=
  (src.filter fun s => RouteVisits.IsVisit (Sof s) τ y).image Prod.fst

variable {E K j} {L : ℕ}

section Helpers

private lemma rvs_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

private lemma rvs_zip_ofFn {α β : Type*} (l : List α) (f : Fin l.length → β) :
    l.zip (List.ofFn f) = List.ofFn fun i => (l[i], f i) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

variable {A : ℕ} {y : W → ℕ} {af : ℝ}

private lemma rvs_flag_sum (nodes : List (Node E.F.N W)) :
    ∑ fls ∈ flagLists E nodes.length,
      ((nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod =
    (nodes.map fun nd => ∑ fl ∈ flagSet q E.a E.b, rawF E A y nd.1 nd.2 fl).prod := by
  unfold flagLists
  rw [sum_image (fun f _ g _ h => List.ofFn_injective h)]
  rw [← Fin.prod_univ_fun_getElem, prod_univ_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [rvs_zip_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma rvs_labelled_sum (hA : 0 < A) (Sset : Finset W) :
    ∑ h ∈ labelledOver E y Sset, (2 / (A : ℝ)) ^ (rows h \ vis E.a E.b y).card ≤
      Real.exp (4 * Sset.card / A) := by
  set x : ℝ := 2 / A with hxdef
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hx : 0 ≤ x := by positivity
  set V := vis E.a E.b y with hV
  have hinj : Set.InjOn (fun h : Finset W × Finset W => (h.1 \ V, h.2 \ V))
      (labelledOver E y Sset) := by
    intro h hh h' hh' heq
    simp only [Prod.mk.injEq] at heq
    simp only [labelledOver, coe_filter, mem_product, mem_powerset] at hh hh'
    obtain ⟨⟨h1S, h2S⟩, -, hv⟩ := hh
    obtain ⟨⟨h1S', h2S'⟩, -, hv'⟩ := hh'
    obtain ⟨e1, e2⟩ := heq
    have key : ∀ v, v ∈ V → v ∈ Sset → ((v ∈ h.1 ↔ v ∈ h'.1) ∧ (v ∈ h.2 ↔ v ∈ h'.2)) := by
      intro v hvV hvS
      have hm : v ∈ Sset ∩ V := mem_inter.mpr ⟨hvS, hvV⟩
      obtain ⟨a1, a2⟩ := hv v hm
      obtain ⟨b1, b2⟩ := hv' v hm
      exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
    have nv : ∀ (P Q : Finset W), P \ V = Q \ V → ∀ v, v ∉ V → (v ∈ P ↔ v ∈ Q) := by
      intro P Q hPQ v hv
      have := congrArg (fun S => v ∈ S) hPQ
      simp only [mem_sdiff, eq_iff_iff] at this
      tauto
    refine Prod.ext ?_ ?_
    · ext v
      by_cases hvV : v ∈ V
      · constructor
        · intro hvh; exact ((key v hvV (h1S hvh)).1).mp hvh
        · intro hvh; exact ((key v hvV (h1S' hvh)).1).mpr hvh
      · exact nv _ _ e1 v hvV
    · ext v
      by_cases hvV : v ∈ V
      · constructor
        · intro hvh; exact ((key v hvV (h2S hvh)).2).mp hvh
        · intro hvh; exact ((key v hvV (h2S' hvh)).2).mpr hvh
      · exact nv _ _ e2 v hvV
  have hsub : (labelledOver E y Sset).image (fun h : Finset W × Finset W => (h.1 \ V, h.2 \ V))
      ⊆ Sset.powerset ×ˢ Sset.powerset := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hp
    simp only [labelledOver, mem_filter, mem_product, mem_powerset] at hh
    simp only [mem_product, mem_powerset]
    exact ⟨sdiff_subset.trans hh.1.1, sdiff_subset.trans hh.1.2⟩
  calc ∑ h ∈ labelledOver E y Sset, x ^ (rows h \ V).card
      = ∑ h ∈ labelledOver E y Sset, x ^ (h.1 \ V).card * x ^ (h.2 \ V).card := by
        refine sum_congr rfl fun h hh => ?_
        simp only [labelledOver, mem_filter] at hh
        rw [← pow_add, ← card_union_of_disjoint (hh.2.1.mono sdiff_subset sdiff_subset)]
        unfold rows
        rw [union_sdiff_distrib]
    _ = ∑ p ∈ (labelledOver E y Sset).image (fun h : Finset W × Finset W => (h.1 \ V, h.2 \ V)),
          x ^ p.1.card * x ^ p.2.card :=
          (sum_image (f := fun p : Finset W × Finset W => x ^ p.1.card * x ^ p.2.card) hinj).symm
    _ ≤ ∑ p ∈ Sset.powerset ×ˢ Sset.powerset, x ^ p.1.card * x ^ p.2.card :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ P ∈ Sset.powerset, x ^ P.card) * (∑ Q ∈ Sset.powerset, x ^ Q.card) := by
        rw [sum_product, sum_mul_sum]
    _ = (x + 1) ^ Sset.card * (x + 1) ^ Sset.card := by
        have := sum_pow_mul_eq_add_pow x (1 : ℝ) Sset
        simp only [one_pow, mul_one] at this
        rw [this]
    _ ≤ Real.exp x ^ Sset.card * Real.exp x ^ Sset.card := by
        have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
        have h2 : (x + 1) ^ Sset.card ≤ Real.exp x ^ Sset.card :=
          pow_le_pow_left₀ (by linarith) h1 _
        exact mul_le_mul h2 h2 (by positivity) (by positivity)
    _ = Real.exp (4 * Sset.card / A) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hxdef]
        congr 1
        field_simp
        ring

private lemma rvs_V1_card (r : Record E.F.N W) (fls : List Flag) :
    (V1 E y af r fls).card ≤ q * (donorPos E y r fls).card := by
  have : V1 E y af r fls ⊆ (donorPos E y r fls).biUnion fun w => G.neighborFinset w := by
    intro s hs
    simp only [V1, mem_filter] at hs
    obtain ⟨_, w, hw, hws⟩ := hs
    exact mem_biUnion.2 ⟨w, hw, (G.mem_neighborFinset w s).2 hws⟩
  calc _ ≤ _ := card_le_card this
    _ ≤ ∑ w ∈ donorPos E y r fls, (G.neighborFinset w).card := card_biUnion_le
    _ ≤ ∑ w ∈ donorPos E y r fls, q := sum_le_sum fun v _ => by
          rw [G.card_neighborFinset_eq_degree]; have := E.F.degree v; omega
    _ = q * _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma rvs_list_pow {α : Type*} (l : List α) (c : ℝ) (g : α → ℕ) :
    (l.map fun x => c * 2 ^ g x).prod = c ^ l.length * 2 ^ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ,
      pow_add]
    ring


private lemma rvs_inner (hA : 0 < A) (r : Record E.F.N W) (fls : List Flag)
    (hkw : ∀ κ, 0 ≤ keyWeight E A y κ)
    (hP : 0 ≤ ((r.nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod) :
    ∑ κ ∈ (E.RURec r).powerset.biUnion (fun T =>
        (labelledOver E y (E.VHRec af r)).biUnion fun h0 =>
          (labelledOver E y (V1 E y af r fls)).biUnion fun h1 =>
            T.powerset.image fun tr => (⟨r, fls, T, h0, h1, tr⟩ : Key E.F.N W)),
        keyWeight E A y κ ≤
      ((r.nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod *
        ((3 : ℝ) ^ (E.RURec r).card * Real.exp (4 * (E.VHRec af r).card / A) *
          Real.exp (4 * (V1 E y af r fls).card / A)) := by
  set P := ((r.nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod with hPdef
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  calc _ ≤ ∑ T ∈ (E.RURec r).powerset, ∑ h0 ∈ labelledOver E y (E.VHRec af r),
          ∑ h1 ∈ labelledOver E y (V1 E y af r fls), ∑ tr ∈ T.powerset,
            keyWeight E A y ⟨r, fls, T, h0, h1, tr⟩ := by
        refine (rvs_sum_biUnion_le _ _ _ hkw).trans (sum_le_sum fun T _ => ?_)
        refine (rvs_sum_biUnion_le _ _ _ hkw).trans (sum_le_sum fun h0 _ => ?_)
        refine (rvs_sum_biUnion_le _ _ _ hkw).trans (sum_le_sum fun h1 _ => ?_)
        exact sum_image_le_of_nonneg (f := keyWeight E A y) fun κ _ => hkw κ
    _ = P * ((∑ T ∈ (E.RURec r).powerset, (2 : ℝ) ^ T.card) *
          (∑ h0 ∈ labelledOver E y (E.VHRec af r),
            (2 / (A : ℝ)) ^ (rows h0 \ vis E.a E.b y).card) *
          (∑ h1 ∈ labelledOver E y (V1 E y af r fls),
            (2 / (A : ℝ)) ^ (rows h1 \ vis E.a E.b y).card)) := by
        conv_rhs => rw [mul_assoc (∑ T ∈ _, _), sum_mul_sum, sum_mul_sum]
        simp only [mul_sum]
        refine sum_congr rfl fun T _ => sum_congr rfl fun h0 _ => sum_congr rfl fun h1 _ => ?_
        simp only [keyWeight]
        rw [sum_const, card_powerset, nsmul_eq_mul, ← hPdef]
        push_cast
        ring
    _ ≤ P * ((3 : ℝ) ^ (E.RURec r).card * Real.exp (4 * (E.VHRec af r).card / A) *
          Real.exp (4 * (V1 E y af r fls).card / A)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP
        have h3 : ∑ T ∈ (E.RURec r).powerset, (2 : ℝ) ^ T.card = 3 ^ (E.RURec r).card := by
          have := sum_pow_mul_eq_add_pow (2 : ℝ) 1 (E.RURec r)
          simp only [one_pow, mul_one] at this
          rw [this]
          norm_num
        rw [h3]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (rvs_labelled_sum hA _) (by positivity))
          (rvs_labelled_sum hA _) (sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma rvs_ksz_label (X : W → ℕ) (β : Fin E.F.N ⊕ W) :
    ksz (E.label X β) = (E.usersIn X β).card := by
  rw [← E.rows_label X β]
  unfold ksz rows
  rw [card_union_of_disjoint]
  unfold Explorer.label
  exact disjoint_filter.2 fun v _ h1 h2 => E.ne (h1.symm.trans h2)

private lemma rvs_ksz_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    ((E.fullRecord X j).nodes.map fun nd => ksz nd.2).sum = E.Wc X j := by
  simp only [Explorer.fullRecord, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (E.found_nodup X j)]
  rw [(E.m_le X hj hX).2]
  refine sum_congr rfl fun β _ => rvs_ksz_label X β

private lemma rvs_length_le (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    (E.fullRecord X j).nodes.length ≤ E.Wc X j := by
  have h := (E.m_le X hj hX).1
  simp only [Explorer.fullRecord, List.length_map]
  rw [← List.toFinset_card_of_nodup (E.found_nodup X j)]
  exact h


end Helpers

private lemma rvs_sum_le_inj {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (e : α → β) (hg : ∀ b ∈ t, 0 ≤ g b) (he : ∀ a ∈ s, e a ∈ t)
    (hinj : ∀ a ∈ s, ∀ a' ∈ s, e a = e a' → a = a') (hfg : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image e, g b := (sum_image fun a ha a' ha' h => hinj a ha a' ha' h).symm
    _ ≤ ∑ b ∈ t, g b := sum_le_sum_of_subset_of_nonneg (fun b hb => by
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          exact he a ha) fun b hb _ => hg b hb

private lemma rvs_C5_ge_one (haf : 0 < K.af) : 1 ≤ C5 E K.af := by
  have hlam : 0 ≤ E.lam := by
    unfold Explorer.lam
    have := E.F.ηpos
    have := E.F.χpos
    positivity
  unfold C5
  have h1 : (1 : ℝ) ≤ 1 + Real.exp (2 * releaseC.{u}) := by linarith [Real.exp_pos (2 * releaseC.{u})]
  have h2 : (1 : ℝ) ≤ 1 + 16 * Real.exp (1 / 4) := by linarith [Real.exp_pos (1 / 4 : ℝ)]
  have h3 : (1 : ℝ) ≤ Real.exp (8 * E.lam / K.af) := Real.one_le_exp (by positivity)
  have h12 : (1 : ℝ) ≤ 2 * (1 + Real.exp (2 * releaseC.{u})) := by linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h12 h2) h3

/-- The sum over the record box. -/
theorem keyBox_sum (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (W → ℕ)}
    (hsrc : ∀ X ∈ src, X ∈ E.marked j ∧ E.Wc X j ≤ L) (y : W → ℕ) :
    ∑ κ ∈ keyBox E y K.af src j, keyWeight E ⌊K.af * q⌋₊ y κ ≤
      Mkey E K L * ∑ r ∈ src.image (fun X => E.fullRecord X j),
        (r.nodes.map fun nd => psi E ⌊K.af * q⌋₊ y K.af nd.1 nd.2).prod := by
  obtain ⟨hA0, hA⟩ := floor_spec hR.choice hR.small
  have hq4 : 4 ≤ q := by have := hR.q10; omega
  have haf : 0 < K.af := hR.choice.af
  have hkw : ∀ κ, 0 ≤ keyWeight E ⌊K.af * q⌋₊ y κ := keyWeight_nonneg hq4
  have hraw : ∀ β z fl, 0 ≤ rawF E ⌊K.af * q⌋₊ y β z fl := rawF_nonneg hq4
  have hlam : 0 ≤ E.lam := by
    unfold Explorer.lam
    have := E.F.ηpos
    have := E.F.χpos
    positivity
  have hC5 : 1 ≤ C5 E K.af := rvs_C5_ge_one haf
  have hqpos : (0 : ℝ) < q := by have := hR.q10; exact_mod_cast (show 0 < q by omega)
  unfold keyBox
  refine (rvs_sum_biUnion_le _ _ _ hkw).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  obtain ⟨hXm, hXL⟩ := hsrc X hX
  have hXu : E.IsUser X j := (mem_filter.mp hXm).2
  set A := ⌊K.af * q⌋₊ with hAdef
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA0
  set n := (E.fullRecord X j).nodes.length with hn
  have hnW : n ≤ E.Wc X j := rvs_length_le X hj hXu
  have hnL : n ≤ L := hnW.trans hXL
  have hPnn : ∀ fls : List Flag,
      0 ≤ (((E.fullRecord X j).nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod := by
    intro fls
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact hraw _ _ _
  set Cst : ℝ := 3 ^ E.Wc X j * Real.exp (4 * (E.VH X j K.af).card / A) *
    Real.exp (4 * ((q * (2 * n) : ℕ) : ℝ) / A) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hfls : ∀ fls ∈ (flagLists E n).filter
      (fun fls => (donorPos E y (E.fullRecord X j) fls).card ≤ 2 * n),
      ∑ κ ∈ (E.RURec (E.fullRecord X j)).powerset.biUnion (fun T =>
        (labelledOver E y (E.VHRec K.af (E.fullRecord X j))).biUnion fun h0 =>
          (labelledOver E y (V1 E y K.af (E.fullRecord X j) fls)).biUnion fun h1 =>
            T.powerset.image fun tr =>
              (⟨E.fullRecord X j, fls, T, h0, h1, tr⟩ : Key E.F.N W)),
        keyWeight E A y κ ≤
      (((E.fullRecord X j).nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod * Cst := by
    intro fls hfl
    have hd := (mem_filter.mp hfl).2
    refine (rvs_inner (af := K.af) hA0 _ fls hkw (hPnn fls)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hPnn fls)
    rw [← E.VH_eq_rec X hj, ← E.RU_eq_rec X hj]
    have hV1 : ((V1 E y K.af (E.fullRecord X j) fls).card : ℝ) ≤ ((q * (2 * n) : ℕ) : ℝ) := by
      exact_mod_cast (rvs_V1_card _ fls).trans (Nat.mul_le_mul_left q hd)
    have he : Real.exp (4 * ((V1 E y K.af (E.fullRecord X j) fls).card : ℝ) / A) ≤
        Real.exp (4 * ((q * (2 * n) : ℕ) : ℝ) / A) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hA'.le)
      linarith
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hpsi : ∀ nd : Node E.F.N W, ∑ fl ∈ flagSet q E.a E.b, rawF E A y nd.1 nd.2 fl =
      psi E A y K.af nd.1 nd.2 * (C5 E K.af * 2 ^ ksz nd.2) := by
    intro nd
    unfold psi
    rw [div_mul_cancel₀]
    have : 0 < C5 E K.af := lt_of_lt_of_le one_pos hC5
    positivity
  set Pp := ((E.fullRecord X j).nodes.map fun nd => psi E A y K.af nd.1 nd.2).prod with hPp
  have hPp0 : 0 ≤ Pp := by
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
    exact psi_nonneg hq4 haf _ _
  -- the numeric bound
  have hWL : (E.Wc X j : ℝ) ≤ L := by exact_mod_cast hXL
  have hnL' : (n : ℝ) ≤ L := by exact_mod_cast hnL
  have hqA : (q : ℝ) ≤ 2 * A / K.af := by
    rw [le_div_iff₀ haf]
    nlinarith
  have hVH : ((E.VH X j K.af).card : ℝ) ≤ (1 + 2 * E.lam / K.af) * E.Wc X j * q := by
    have h := E.VH_card X hj hXu haf
    rw [div_le_iff₀ hqpos] at h
    exact h
  have hc : 0 ≤ 1 + 2 * E.lam / K.af := by positivity
  have ha1 : 4 * ((E.VH X j K.af).card : ℝ) / A ≤ 8 * (1 + 2 * E.lam / K.af) / K.af * L := by
    rw [div_le_iff₀ hA']
    have h1 : (1 + 2 * E.lam / K.af) * E.Wc X j * q ≤ (1 + 2 * E.lam / K.af) * L * (2 * A / K.af) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWL hc) hqA hqpos.le (by positivity)
    have e : 8 * (1 + 2 * E.lam / K.af) / K.af * L * A =
        4 * ((1 + 2 * E.lam / K.af) * L * (2 * A / K.af)) := by ring
    rw [e]
    linarith
  have ha2 : 4 * ((q * (2 * n) : ℕ) : ℝ) / A ≤ 16 / K.af * L := by
    rw [div_le_iff₀ hA']
    push_cast
    have h1 : (q : ℝ) * n ≤ (2 * A / K.af) * L :=
      mul_le_mul hqA hnL' (Nat.cast_nonneg _) (by positivity)
    have e : 16 / K.af * L * A = 8 * ((2 * A / K.af) * L) := by ring
    rw [e]
    nlinarith
  have hnum : Cst * (C5 E K.af ^ n * 2 ^ E.Wc X j) ≤ Mkey E K L := by
    unfold Mkey
    rw [hCst]
    have h32 : (3 : ℝ) ^ E.Wc X j * 2 ^ E.Wc X j ≤ 6 ^ L := by
      rw [← mul_pow]
      norm_num
      exact pow_le_pow_right₀ (by norm_num) hXL
    have hC5n : C5 E K.af ^ n ≤ C5 E K.af ^ L := pow_le_pow_right₀ hC5 hnL
    have hexp : Real.exp (4 * ((E.VH X j K.af).card : ℝ) / A) *
        Real.exp (4 * ((q * (2 * n) : ℕ) : ℝ) / A) ≤
          Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    calc 3 ^ E.Wc X j * Real.exp (4 * ((E.VH X j K.af).card : ℝ) / A) *
          Real.exp (4 * ((q * (2 * n) : ℕ) : ℝ) / A) * (C5 E K.af ^ n * 2 ^ E.Wc X j)
        = ((3 : ℝ) ^ E.Wc X j * 2 ^ E.Wc X j) * C5 E K.af ^ n *
          (Real.exp (4 * ((E.VH X j K.af).card : ℝ) / A) *
            Real.exp (4 * ((q * (2 * n) : ℕ) : ℝ) / A)) := by ring
      _ ≤ 6 ^ L * C5 E K.af ^ L *
          Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L) := by
        gcongr
      _ = (C5 E K.af * 6) ^ L *
          Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L) := by
        rw [mul_pow]; ring
  calc _ ≤ ∑ fls ∈ (flagLists E n).filter
          (fun fls => (donorPos E y (E.fullRecord X j) fls).card ≤ 2 * n),
        (((E.fullRecord X j).nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod * Cst :=
        (rvs_sum_biUnion_le _ _ _ hkw).trans (sum_le_sum hfls)
    _ ≤ ∑ fls ∈ flagLists E n,
        (((E.fullRecord X j).nodes.zip fls).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod * Cst :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun fls _ _ =>
          mul_nonneg (hPnn fls) hCst0
    _ = Cst * (Pp * (C5 E K.af ^ n * 2 ^ E.Wc X j)) := by
        rw [← sum_mul, hn, rvs_flag_sum, mul_comm]
        congr 1
        simp only [hpsi]
        rw [List.prod_map_mul, rvs_list_pow, rvs_ksz_sum X hj hXu]
    _ = Pp * (Cst * (C5 E K.af ^ n * 2 ^ E.Wc X j)) := by ring
    _ ≤ Pp * Mkey E K L := mul_le_mul_of_nonneg_left hnum hPp0
    _ = Mkey E K L * Pp := mul_comm _ _

/-- First half: injection of the label sequences into the record box. -/
theorem first_sum (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (Source W)}
    (hsrc : ∀ s ∈ src, SrcOK E K j L s) (τ : ℕ) (y : W → ℕ) :
    ∑ ls ∈ firstLabels E K j src τ y, factorProd (fun _ => factor G q ⌊K.af * q⌋₊) ls ≤
      ∑ κ ∈ keyBox E y K.af (visitors E K j src τ y) j,
        keyWeight E ⌊K.af * q⌋₊ y κ := by
  classical
  have hq4 : 4 ≤ q := by have := hR.q10; omega
  have hkw : ∀ κ, 0 ≤ keyWeight E ⌊K.af * q⌋₊ y κ := keyWeight_nonneg hq4
  have hreal : ∀ ls ∈ firstLabels E K j src τ y, ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).at' p.2 τ).1 = y ∧ labelList (Sof p.1).label (Sof p.1).init p.2 = ls := by
    intro ls hls
    simp only [firstLabels, mem_biUnion, mem_image, mem_filter] at hls
    obtain ⟨s, hs, l, ⟨hl, hy⟩, rfl⟩ := hls
    exact ⟨(s, l), hs, hl, hy, rfl⟩
  let e : List (Label W) → Key E.F.N W := fun ls =>
    if h : ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).at' p.2 τ).1 = y ∧ labelList (Sof p.1).label (Sof p.1).init p.2 = ls
    then keyOf E K.af j h.choose.1 h.choose.2 τ false
    else ⟨⟨0, [], [], 0⟩, [], ∅, (∅, ∅), (∅, ∅), ∅⟩
  have he : ∀ ls ∈ firstLabels E K j src τ y, ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).at' p.2 τ).1 = y ∧ labelList (Sof p.1).label (Sof p.1).init p.2 = ls ∧
          e ls = keyOf E K.af j p.1 p.2 τ false := by
    intro ls hls
    have h := hreal ls hls
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
      h.choose_spec.2.2.2, by simp only [e, dif_pos h]⟩
  refine rvs_sum_le_inj e (fun κ _ => hkw κ) ?_ ?_ ?_
  · intro ls hls
    obtain ⟨p, hp, hl, hy, -, hep⟩ := he ls hls
    rw [hep]
    unfold visitors
    refine keyOf_mem hR hj ?_ (hsrc p.1 hp) hl false ?_
    · exact mem_filter.mpr ⟨hp, p.2, hl, Or.inl hy⟩
    · simpa using hy
  · intro ls hls ls' hls' heq
    obtain ⟨p, hp, hl, hy, rfl, hep⟩ := he ls hls
    obtain ⟨p', hp', hl', hy', rfl, hep'⟩ := he ls' hls'
    rw [hep, hep'] at heq
    exact first_determined hR hj (hsrc p.1 hp) (hsrc p'.1 hp') hl hl' (hy.trans hy'.symm) heq
  · intro ls hls
    obtain ⟨p, hp, hl, hy, rfl, hep⟩ := he _ hls
    rw [hep, ← hy]
    exact factor_first hR hj (hsrc p.1 hp) hl

/-- Second half: injection of the records of `secondRecords` into the record box. -/
theorem second_sum (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (Source W)}
    (hsrc : ∀ s ∈ src, SrcOK E K j L s) (τ : ℕ) (y : W → ℕ) :
    ∑ r ∈ secondLabels E K j src τ y, factorProd (fun _ => factor G q ⌊K.af * q⌋₊) r.1 ≤
      ∑ κ ∈ keyBox E y K.af (visitors E K j src τ y) j,
        keyWeight E ⌊K.af * q⌋₊ y κ := by
  classical
  have hq4 : 4 ≤ q := by have := hR.q10; omega
  have hkw : ∀ κ, 0 ≤ keyWeight E ⌊K.af * q⌋₊ y κ := keyWeight_nonneg hq4
  have hreal : ∀ r ∈ secondLabels E K j src τ y, ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).nB ≤ τ ∧ (Sof p.1).secondAt p.2 τ = y) ∧
          (labelList (Sof p.1).label (Sof p.1).init p.2, (Sof p.1).trackedAt p.2 τ,
            (Sof p.1).a, (Sof p.1).b) = r := by
    intro r hr
    simp only [secondLabels, mem_biUnion, mem_image, mem_filter] at hr
    obtain ⟨s, hs, l, ⟨hl, hy⟩, rfl⟩ := hr
    exact ⟨(s, l), hs, hl, hy, rfl⟩
  let e : List (Label W) × Finset W × ℕ × ℕ → Key E.F.N W := fun r =>
    if h : ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).nB ≤ τ ∧ (Sof p.1).secondAt p.2 τ = y) ∧
          (labelList (Sof p.1).label (Sof p.1).init p.2, (Sof p.1).trackedAt p.2 τ,
            (Sof p.1).a, (Sof p.1).b) = r
    then keyOf E K.af j h.choose.1 h.choose.2 τ true
    else ⟨⟨0, [], [], 0⟩, [], ∅, (∅, ∅), (∅, ∅), ∅⟩
  have he : ∀ r ∈ secondLabels E K j src τ y, ∃ p : Source W × List (State W),
      p.1 ∈ src ∧ p.2 ∈ (Sof p.1).chain.runs 0 τ (Sof p.1).init ∧
        ((Sof p.1).nB ≤ τ ∧ (Sof p.1).secondAt p.2 τ = y) ∧
          (labelList (Sof p.1).label (Sof p.1).init p.2, (Sof p.1).trackedAt p.2 τ,
            (Sof p.1).a, (Sof p.1).b) = r ∧
          e r = keyOf E K.af j p.1 p.2 τ true := by
    intro r hr
    have h := hreal r hr
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
      h.choose_spec.2.2.2, by simp only [e, dif_pos h]⟩
  refine rvs_sum_le_inj e (fun κ _ => hkw κ) ?_ ?_ ?_
  · intro r hr
    obtain ⟨p, hp, hl, ⟨hτ, hy⟩, -, hep⟩ := he r hr
    rw [hep]
    unfold visitors
    refine keyOf_mem hR hj ?_ (hsrc p.1 hp) hl true ?_
    · exact mem_filter.mpr ⟨hp, p.2, hl, Or.inr ⟨hτ, hy⟩⟩
    · rw [if_pos rfl]
      exact ⟨hτ, hy⟩
  · intro r hr r' hr' heq
    obtain ⟨p, hp, hl, ⟨hτ, hy⟩, rfl, hep⟩ := he r hr
    obtain ⟨p', hp', hl', ⟨hτ', hy'⟩, rfl, hep'⟩ := he r' hr'
    rw [hep, hep'] at heq
    obtain ⟨h1, h2⟩ := second_determined hR hj (hsrc p.1 hp) (hsrc p'.1 hp') hl hl' hτ hτ'
      (hy.trans hy'.symm) heq
    rw [h1, h2]
    rfl
  · intro r hr
    obtain ⟨p, hp, hl, ⟨hτ, hy⟩, rfl, hep⟩ := he _ hr
    rw [hep, ← hy]
    exact factor_second hR hj (hsrc p.1 hp) hl hτ

/-- **`route:visits`** for one exploration: the realised records at a visit have total
factor at most `2 Mtag`. -/
theorem visit_sum (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (Source W)}
    (hsrc : ∀ s ∈ src, SrcOK E K j L s) (τ : ℕ) (y : W → ℕ) :
    ∑ ls ∈ firstLabels E K j src τ y, factorProd (fun _ => factor G q ⌊K.af * q⌋₊) ls +
      ∑ r ∈ secondLabels E K j src τ y, factorProd (fun _ => factor G q ⌊K.af * q⌋₊) r.1 ≤
        2 * Mtag E K L := by
  classical
  have h1 := first_sum hR hj hsrc τ y
  have h2 := second_sum hR hj hsrc τ y
  have hvis : ∀ X ∈ visitors E K j src τ y, X ∈ E.marked j ∧ E.Wc X j ≤ L := by
    intro X hX
    unfold visitors at hX
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hX
    have hok := hsrc s (mem_filter.mp hs).1
    exact ⟨mem_filter.mpr ⟨hok.good.proper, hok.good.mark⟩, hok.good.W_le⟩
  have h3 := keyBox_sum hR hj hvis y
  obtain ⟨hA0, hA⟩ := floor_spec hR.choice hR.small
  have hpot : ∀ X ∈ visitors E K j src τ y,
      pot E y K.af (E.fullRecord X j) (E.pattern X j).length ≤ Bpot E K L := by
    intro X hX
    unfold visitors at hX
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hX
    obtain ⟨hs, hvisit⟩ := mem_filter.mp hs
    have hok := hsrc s hs
    exact pot_le hR.choice hok.good hR.aq hR.bq hok.tree hR.eta hR.q10 hvisit
  have h4 := replay_bound (A := ⌊K.af * q⌋₊) (y := y) (by have := hR.q10; omega) hR.aq hR.bq
    hR.choice.af hA hA0 (fun X hX => (hvis X hX).1) hj (fun X hX => (hvis X hX).2) hpot
  have hMkey : 0 ≤ Mkey E K L := by
    unfold Mkey C5
    positivity
  have hM : ∑ κ ∈ keyBox E y K.af (visitors E K j src τ y) j, keyWeight E ⌊K.af * q⌋₊ y κ ≤
      Mtag E K L := by
    refine h3.trans ?_
    unfold Mtag
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hMkey
  linarith

/-- The bound is exponential in `L` only: `Mtag ≤ e^{c L}` with `c` depending on the
fixed parameters (`C₅`, `C₇`, `C₃`, `a`, `λ_∂`). -/
theorem Mtag_le (hK : Choice E K) :
    Mtag E K L ≤ Real.exp ((Real.log (C5 E K.af * 6) + 8 * (1 + 2 * E.lam / K.af) / K.af +
      16 / K.af + 3 + C7 E K.af * (6 + K.C3) + 1 + Real.log 64) * L) := by
  have hC5 : 0 < C5 E K.af * 6 := by
    unfold C5
    positivity
  have e1 : (C5 E K.af * 6) ^ L = Real.exp (L * Real.log (C5 E K.af * 6)) := by
    rw [Real.exp_nat_mul, Real.exp_log hC5]
  have e2 : (64 : ℝ) ^ L = Real.exp (L * Real.log 64) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h3 : ((L : ℝ) + 1) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  unfold Mtag Mkey Bpot
  rw [e1, e2]
  calc Real.exp (L * Real.log (C5 E K.af * 6)) *
        Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L) *
        Real.exp (3 * L + C7 E K.af * (6 + K.C3) * L) * ((L + 1) * Real.exp (L * Real.log 64))
      ≤ Real.exp (L * Real.log (C5 E K.af * 6)) *
        Real.exp ((8 * (1 + 2 * E.lam / K.af) / K.af + 16 / K.af) * L) *
        Real.exp (3 * L + C7 E K.af * (6 + K.C3) * L) * (Real.exp L * Real.exp (L * Real.log 64)) := by
        gcongr
    _ = _ := by
        simp only [← Real.exp_add]
        congr 1
        ring

end Endpoint.External.RouteVisits
