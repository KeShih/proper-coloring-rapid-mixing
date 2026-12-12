import Endpoint.External.JointSupportWeight

/-! # The retained support `R(z)`, `eq:retain` and `support:fiber`

`R(z)` retains the minimum of each nonempty class (key order: nondegree,
then index) and then the first remaining users in key order, until
`min(k(z), 127)` users are retained. It is idempotent, preserves the class
minima, and

* `eq:retain` (global form): at any proper exterior,
  `H(z) ≤ H(R(z)) ∏_{v ∈ z \ R(z)} C/(D_v+1)` (`retain_count`), where
  `H(z)` counts the completions of the island with exact support `z`;
* on valid supports `w(z) = 2^{(k-127)_+} ∏_{z \ R(z)} C/(D_v+1) · w(R(z))`
  (`weight_retained`);
* `support:fiber`: `Σ_{u : R(u) = R} (1 + k(u)) w(u) ≤ B_* w(R)` (`fiber`).

`global_retain_wC` is `Compression.global_retain` with the explicit constant
`wC = 9784` in place of the opaque `releaseC` (same proof, using
`Endpoint.Support.exact_release` at `C = 9784`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Compression

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- The class minima of a labelled support. -/
def minima (Y : Finset W) (z : Finset W × Finset W) : Finset W :=
  (if h : z.1.Nonempty then {classMin G Y z.1 h} else ∅) ∪
    (if h : z.2.Nonempty then {classMin G Y z.2 h} else ∅)

/-- The retained rows: the class minima, then the first remaining users in key
order, `min(127, |z|)` rows in total for a disjoint support. -/
def kept (Y : Finset W) (z : Finset W × Finset W) : Finset W :=
  minima G Y z ∪ ((z.1 ∪ z.2) \ minima G Y z).filter fun v =>
    (minima G Y z).card +
      (((z.1 ∪ z.2) \ minima G Y z).filter fun u => key G Y u < key G Y v).card < 127

/-- The retained labelled support `R(z)`. -/
def retained (Y : Finset W) (z : Finset W × Finset W) : Finset W × Finset W :=
  (z.1 ∩ kept G Y z, z.2 ∩ kept G Y z)

variable {G q}

private lemma classMin_unique {Y A : Finset W} (h : A.Nonempty) {m : W} (hm : m ∈ A)
    (hle : ∀ v ∈ A, key G Y m ≤ key G Y v) : classMin G Y A h = m := by
  obtain ⟨h1, h2⟩ := classMin_spec (G := G) Y A h
  exact key_injective Y (le_antisymm (h2 m hm) (hle _ h1))

private lemma classMin_sub {Y A A' : Finset W} (hsub : A' ⊆ A) (h : A.Nonempty)
    (hm : classMin G Y A h ∈ A') (h' : A'.Nonempty) :
    classMin G Y A' h' = classMin G Y A h :=
  classMin_unique h' hm fun v hv => (classMin_spec Y A h).2 v (hsub hv)

private lemma minima_subset (Y : Finset W) (z : Finset W × Finset W) :
    minima G Y z ⊆ z.1 ∪ z.2 := by
  unfold minima
  apply union_subset_union
  · split_ifs with h
    · exact singleton_subset_iff.mpr (classMin_spec Y z.1 h).1
    · exact empty_subset _
  · split_ifs with h
    · exact singleton_subset_iff.mpr (classMin_spec Y z.2 h).1
    · exact empty_subset _

private lemma minima_card_le (Y : Finset W) (z : Finset W × Finset W) :
    (minima G Y z).card ≤ 2 := by
  unfold minima
  refine (card_union_le _ _).trans ?_
  have h1 : (if h : z.1.Nonempty then ({classMin G Y z.1 h} : Finset W) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h2 : (if h : z.2.Nonempty then ({classMin G Y z.2 h} : Finset W) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  omega

private lemma kept_subset (Y : Finset W) (z : Finset W × Finset W) :
    kept G Y z ⊆ z.1 ∪ z.2 :=
  union_subset (minima_subset Y z) ((filter_subset _ _).trans sdiff_subset)

omit [Fintype W] [DecidableEq W] in
private lemma rank_lt_card {N : Finset W} (f : W → ℕ) {v : W} (hv : v ∈ N) :
    (N.filter fun u => f u < f v).card < N.card :=
  card_lt_card (filter_ssubset.mpr ⟨v, hv, lt_irrefl _⟩)

omit [Fintype W] [DecidableEq W] in
private lemma rank_strictMono {N : Finset W} (f : W → ℕ) {u v : W} (hu : u ∈ N)
    (huv : f u < f v) :
    (N.filter fun w => f w < f u).card < (N.filter fun w => f w < f v).card := by
  have hsub : (N.filter fun w => f w < f u) ⊆ N.filter fun w => f w < f v := by
    intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans huv⟩
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  exact ⟨u, mem_filter.mpr ⟨hu, huv⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩

omit [Fintype W] in
private lemma rank_filter_card (N : Finset W) {f : W → ℕ} (hf : Function.Injective f) (t : ℕ) :
    (N.filter fun v => (N.filter fun u => f u < f v).card < t).card = min N.card t := by
  set r : W → ℕ := fun v => (N.filter fun u => f u < f v).card with hr
  have hinj : Set.InjOn r N := by
    intro u hu v hv h
    by_contra hne
    rcases lt_or_gt_of_ne (hf.ne hne) with h' | h'
    · exact absurd h (rank_strictMono f hu h').ne
    · exact absurd h (rank_strictMono f hv h').ne'
  have himg : N.image r = range N.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (rank_lt_card f hv)
    · rw [card_range, card_image_of_injOn hinj]
  have h1 : (N.filter fun v => r v < t).image r = (range N.card).filter (· < t) := by
    rw [← himg, filter_image]
  have h2 : (range N.card).filter (· < t) = range (min N.card t) := by
    ext i; simp only [mem_filter, mem_range]; omega
  show (N.filter fun v => r v < t).card = _
  rw [← card_image_of_injOn (hinj.mono (filter_subset _ _)), h1, h2, card_range]

private lemma kept_card (Y : Finset W) (z : Finset W × Finset W) :
    (kept G Y z).card = min (z.1 ∪ z.2).card 127 := by
  have hM := minima_card_le (G := G) Y z
  have hMU := minima_subset (G := G) Y z
  have hMc := card_le_card hMU
  unfold kept
  rw [card_union_of_disjoint (disjoint_of_subset_right (filter_subset _ _) disjoint_sdiff)]
  have : (((z.1 ∪ z.2) \ minima G Y z).filter fun v => (minima G Y z).card +
      (((z.1 ∪ z.2) \ minima G Y z).filter fun u => key G Y u < key G Y v).card < 127) =
      ((z.1 ∪ z.2) \ minima G Y z).filter fun v =>
        (((z.1 ∪ z.2) \ minima G Y z).filter fun u => key G Y u < key G Y v).card <
          127 - (minima G Y z).card := by
    apply filter_congr; intro v _; omega
  rw [this, rank_filter_card _ (key_injective Y), card_sdiff_of_subset hMU]
  omega

theorem retained_subset (Y : Finset W) (z : Finset W × Finset W) :
    (retained G Y z).1 ⊆ z.1 ∧ (retained G Y z).2 ⊆ z.2 := by
  exact ⟨inter_subset_left, inter_subset_left⟩

/-- `R(z)` has `min(k(z), 127)` users. -/
theorem retained_card (Y : Finset W) {z : Finset W × Finset W} (h : Disjoint z.1 z.2) :
    ksize (retained G Y z) = min (ksize z) 127 := by
  unfold ksize retained
  simp only
  rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left h)), ← union_inter_distrib_right,
    inter_eq_right.mpr (kept_subset Y z), kept_card, card_union_of_disjoint h]

/-- The class minima are retained. -/
theorem minima_retained (Y : Finset W) (z : Finset W × Finset W) :
    (∀ h : z.1.Nonempty, classMin G Y z.1 h ∈ (retained G Y z).1) ∧
      ∀ h : z.2.Nonempty, classMin G Y z.2 h ∈ (retained G Y z).2 := by
  refine ⟨fun h => mem_inter.mpr ⟨(classMin_spec Y z.1 h).1, ?_⟩,
    fun h => mem_inter.mpr ⟨(classMin_spec Y z.2 h).1, ?_⟩⟩
  · apply mem_union_left
    unfold minima
    rw [dif_pos h]
    exact mem_union_left _ (mem_singleton_self _)
  · apply mem_union_left
    unfold minima
    rw [dif_pos h]
    exact mem_union_right _ (mem_singleton_self _)

private lemma minima_retained_eq (Y : Finset W) (z : Finset W × Finset W) :
    minima G Y (retained G Y z) = minima G Y z := by
  obtain ⟨s1, s2⟩ := retained_subset (G := G) Y z
  obtain ⟨m1, m2⟩ := minima_retained (G := G) Y z
  unfold minima
  congr 1
  · by_cases h : z.1.Nonempty
    · have h' : (retained G Y z).1.Nonempty := ⟨_, m1 h⟩
      rw [dif_pos h, dif_pos h', classMin_sub s1 h (m1 h) h']
    · have h' : ¬ (retained G Y z).1.Nonempty := fun h' => h (h'.mono s1)
      rw [dif_neg h, dif_neg h']
  · by_cases h : z.2.Nonempty
    · have h' : (retained G Y z).2.Nonempty := ⟨_, m2 h⟩
      rw [dif_pos h, dif_pos h', classMin_sub s2 h (m2 h) h']
    · have h' : ¬ (retained G Y z).2.Nonempty := fun h' => h (h'.mono s2)
      rw [dif_neg h, dif_neg h']

/-- `R(R(z)) = R(z)`. -/
theorem retained_idem (Y : Finset W) (z : Finset W × Finset W) :
    retained G Y (retained G Y z) = retained G Y z := by
  have hmin := minima_retained_eq (G := G) Y z
  obtain ⟨s1, s2⟩ := retained_subset (G := G) Y z
  have hK : kept G Y z ⊆ kept G Y (retained G Y z) := by
    intro v hv
    by_cases hvM : v ∈ minima G Y z
    · exact mem_union_left _ (hmin ▸ hvM)
    · have hvK := hv
      unfold kept at hv ⊢
      rw [hmin]
      rcases mem_union.mp hv with h | h
      · exact absurd h hvM
      · obtain ⟨hvN, hcnt⟩ := mem_filter.mp h
        apply mem_union_right
        refine mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_sdiff] at hvN ⊢
          refine ⟨?_, hvN.2⟩
          rcases mem_union.mp hvN.1 with h1 | h1
          · exact mem_union_left _ (mem_inter.mpr ⟨h1, hvK⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨h1, hvK⟩)
        · refine lt_of_le_of_lt ?_ hcnt
          apply Nat.add_le_add_left
          apply card_le_card
          apply filter_subset_filter
          exact sdiff_subset_sdiff (union_subset_union s1 s2) le_rfl
  have e1 : (retained G Y z).1 ⊆ kept G Y (retained G Y z) := inter_subset_right.trans hK
  have e2 : (retained G Y z).2 ⊆ kept G Y (retained G Y z) := inter_subset_right.trans hK
  show ((retained G Y z).1 ∩ kept G Y (retained G Y z),
    (retained G Y z).2 ∩ kept G Y (retained G Y z)) = retained G Y z
  rw [inter_eq_left.mpr e1, inter_eq_left.mpr e2]

theorem retained_valid {Y : Finset W} {z : Finset W × Finset W} (hz : Valid G Y z) :
    Valid G Y (retained G Y z) := by
  obtain ⟨h1, h2, hd, hi1, hi2⟩ := hz
  obtain ⟨s1, s2⟩ := retained_subset (G := G) Y z
  exact ⟨s1.trans h1, s2.trans h2, disjoint_of_subset_left s1 (disjoint_of_subset_right s2 hd),
    fun u hu v hv => hi1 u (s1 hu) v (s1 hv), fun u hu v hv => hi2 u (s2 hu) v (s2 hv)⟩

private lemma rho_sub {Y A A' : Finset W} (hsub : A' ⊆ A)
    (hmin : ∀ h : A.Nonempty, classMin G Y A h ∈ A') :
    rho G q Y A = (∏ v ∈ A \ A', price G Y v) * rho G q Y A' := by
  by_cases h : A.Nonempty
  · have hm := hmin h
    have h' : A'.Nonempty := ⟨_, hm⟩
    unfold rho
    rw [dif_pos h, dif_pos h', classMin_sub hsub h hm h']
    have hs : A'.erase (classMin G Y A h) ⊆ A.erase (classMin G Y A h) := erase_subset_erase _ hsub
    rw [← prod_sdiff hs]
    have : A.erase (classMin G Y A h) \ A'.erase (classMin G Y A h) = A \ A' := by
      ext v
      simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨hne, hv⟩, hn⟩
        exact ⟨hv, fun hr => hn ⟨hne, hr⟩⟩
      · rintro ⟨hv, hn⟩
        exact ⟨⟨fun he => hn (he ▸ hm), hv⟩, fun hr => hn hr.2⟩
    rw [this]
    ring
  · have h1 : A = ∅ := not_nonempty_iff_eq_empty.mp h
    have h2 : A' = ∅ := subset_empty.mp (h1 ▸ hsub)
    subst h1 h2
    simp [rho]

/-- The weight ratio: `w(z) = 2^{(k-127)_+} ∏_{z \ R(z)} C/(D_v+1) · w(R(z))`. -/
theorem weight_retained {Y : Finset W} {z : Finset W × Finset W} (hz : Valid G Y z) :
    weight G q Y z = (2 : ℝ) ^ (ksize z - 127) *
      ((∏ v ∈ z.1 \ (retained G Y z).1, price G Y v) *
        ∏ v ∈ z.2 \ (retained G Y z).2, price G Y v) * weight G q Y (retained G Y z) := by
  have hR := retained_valid hz
  have hk : ksize (retained G Y z) - 127 = 0 := by
    rw [retained_card Y hz.2.2.1]; omega
  unfold weight
  rw [if_pos hz, if_pos hR, hk, rho_sub (retained_subset Y z).1 (minima_retained Y z).1,
    rho_sub (retained_subset Y z).2 (minima_retained Y z).2]
  ring

private lemma release_wC {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {P : Finset ℕ} {L : V → Finset ℕ} {d : ℕ}
    (hd : Endpoint.Release.Dense H P L d) {a b : ℕ} (hab : a ≠ b) :
    ExactRelease H L a b wC := by
  intro A B v hv hsize
  have h := Endpoint.Support.exact_release hd hab (le_refl (9784 : ℝ)) hsize hv
  unfold Endpoint.Support.price at h
  rw [Endpoint.Support.nonneighbors_eq] at h
  exact h

private lemma islandFactor_nonneg'' (Y : Finset W) {K : ℝ} (hK : 0 ≤ K) (S : Finset W) :
    0 ≤ islandFactor G Y K S :=
  prod_nonneg fun _ _ => div_nonneg hK (by positivity)

omit [Fintype W] in
private lemma attach_filter_map' {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).map (Function.Embedding.subtype _) = S := by
  ext w
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hw; exact ⟨⟨w, hS hw⟩, hw, rfl⟩

omit [Fintype W] in
private lemma card_attach_filter' {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).card = S.card := by
  rw [← card_map (Function.Embedding.subtype _), attach_filter_map' hS]

omit [Fintype W] in
private lemma attach_filter_sdiff' (Y S T : Finset W) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) \ (Y.attach.filter fun v : ↥Y => (v : W) ∈ T) =
      Y.attach.filter fun v : ↥Y => (v : W) ∈ S \ T := by
  ext v
  simp only [mem_sdiff, mem_filter, mem_attach, true_and]

omit [Fintype W] in
private lemma attach_filter_mono' (Y : Finset W) {S T : Finset W} (h : S ⊆ T) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) ⊆ Y.attach.filter fun v : ↥Y => (v : W) ∈ T := by
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

private lemma releaseFactor_inside' {Y S : Finset W} (hS : S ⊆ Y) (K : ℝ) :
    releaseFactor (Order.inside G Y) K (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) =
      islandFactor G Y K S := by
  unfold releaseFactor islandFactor
  conv_rhs => rw [← attach_filter_map' hS]
  rw [prod_map]
  refine prod_congr rfl fun v _ => ?_
  rw [nondeg_inside]
  rfl

/-- `Compression.global_retain` with the explicit constant `wC`. -/
theorem global_retain_wC (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) {Y : Finset W}
    (hY : DenseBlock G q Y) {y : W → ℕ} (hy : y ∈ Ω G (unifList q)) {a b : ℕ} (hab : a ≠ b)
    {A B A' B' : Finset W} (hA : A' ⊆ A) (hB : B' ⊆ B) (h127 : 127 ≤ A'.card + B'.card) :
    ((completions G (unifList q) Y a b y A B).card : ℝ) ≤
      (completions G (unifList q) Y a b y A' B').card *
        islandFactor G Y wC (A \ A') * islandFactor G Y wC (B \ B') := by
  have hK : (0 : ℝ) ≤ wC := by unfold wC; norm_num
  by_cases hAB : A ⊆ Y ∧ B ⊆ Y
  · obtain ⟨hAY, hBY⟩ := hAB
    have hA'Y := hA.trans hAY
    have hB'Y := hB.trans hBY
    have hd := dense_of_block hq hdeg hY y
    have h1 := retain_subset hK (release_wC _ hd hab) (release_wC _ hd hab.symm)
      (attach_filter_mono' Y hA) (attach_filter_mono' Y hB)
      (by rw [card_attach_filter' hA'Y, card_attach_filter' hB'Y]; exact h127)
    rw [completions_card _ hy a b hAY hBY, completions_card _ hy a b hA'Y hB'Y]
    rw [attach_filter_sdiff', attach_filter_sdiff',
      releaseFactor_inside' (sdiff_subset.trans hAY),
      releaseFactor_inside' (sdiff_subset.trans hBY)] at h1
    exact h1
  · have he : completions G (unifList q) Y a b y A B = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hAB ?_
      obtain ⟨_, _, hxa, hxb⟩ := mem_filter.mp hx
      exact ⟨hxa ▸ filter_subset _ _, hxb ▸ filter_subset _ _⟩
    rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (islandFactor_nonneg'' Y hK _))
      (islandFactor_nonneg'' Y hK _)

private lemma price_nonneg (Y : Finset W) (v : W) : 0 ≤ price G Y v := by
  unfold price wC; positivity

/-- `eq:retain` at a proper exterior, for the retained support `R(z)`. -/
theorem retain_count (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) {Y : Finset W}
    (hY : DenseBlock G q Y) {y : W → ℕ} (hy : y ∈ Ω G (unifList q)) {a b : ℕ} (hab : a ≠ b)
    (z : Finset W × Finset W) :
    ((completions G (unifList q) Y a b y z.1 z.2).card : ℝ) ≤
      ((∏ v ∈ z.1 \ (retained G Y z).1, price G Y v) *
        ∏ v ∈ z.2 \ (retained G Y z).2, price G Y v) *
      (completions G (unifList q) Y a b y (retained G Y z).1 (retained G Y z).2).card := by
  obtain ⟨s1, s2⟩ := retained_subset (G := G) Y z
  by_cases hd : Disjoint z.1 z.2
  · have hc := retained_card (G := G) Y hd
    unfold ksize at hc
    by_cases hk : 127 ≤ ksize z
    · unfold ksize at hk
      have h := global_retain_wC hq hdeg hY hy hab s1 s2 (by omega)
      unfold islandFactor at h
      calc _ ≤ _ := h
        _ = _ := by unfold price; ring
    · unfold ksize at hk
      have c1 := card_le_card s1
      have c2 := card_le_card s2
      have e1 : (retained G Y z).1 = z.1 := eq_of_subset_of_card_le s1 (by omega)
      have e2 : (retained G Y z).2 = z.2 := eq_of_subset_of_card_le s2 (by omega)
      rw [e1, e2]; simp
  · have he : completions G (unifList q) Y a b y z.1 z.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hd ?_
      obtain ⟨_, _, hxa, hxb⟩ := mem_filter.mp hx
      rw [← hxa, ← hxb]
      exact disjoint_filter.mpr fun v _ h1 h2 => hab (h1.symm.trans h2)
    rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun v _ => price_nonneg Y v)
      (prod_nonneg fun v _ => price_nonneg Y v)) (Nat.cast_nonneg _)

omit [Fintype W] [DecidableEq W] in
private lemma sum_powerset_prod (c : Finset W) (a : W → ℝ) :
    ∑ E ∈ c.powerset, ∏ v ∈ E, a v = ∏ v ∈ c, (1 + a v) :=
  (prod_one_add c).symm

omit [Fintype W] in
private lemma sum_powerset_card_prod (c : Finset W) {a : W → ℝ} (ha : ∀ v, 0 ≤ a v) :
    ∑ E ∈ c.powerset, (E.card : ℝ) * ∏ v ∈ E, a v ≤
      (∑ v ∈ c, a v) * ∏ v ∈ c, (1 + a v) := by
  induction c using Finset.induction_on with
  | empty => simp
  | @insert x c hx ih =>
    rw [sum_powerset_insert hx, sum_insert hx, prod_insert hx]
    have h2 : ∑ E ∈ c.powerset, ((insert x E).card : ℝ) * ∏ v ∈ insert x E, a v =
        a x * ∑ E ∈ c.powerset, ((E.card : ℝ) + 1) * ∏ v ∈ E, a v := by
      rw [mul_sum]
      refine sum_congr rfl fun E hE => ?_
      have hxE : x ∉ E := fun h => hx (mem_powerset.mp hE h)
      rw [card_insert_of_notMem hxE, prod_insert hxE]
      push_cast
      ring
    have h3 : ∑ E ∈ c.powerset, ((E.card : ℝ) + 1) * ∏ v ∈ E, a v =
        ∑ E ∈ c.powerset, (E.card : ℝ) * ∏ v ∈ E, a v + ∏ v ∈ c, (1 + a v) := by
      rw [← sum_powerset_prod, ← sum_add_distrib]
      exact sum_congr rfl fun E _ => by ring
    rw [h2, h3]
    have hF : 0 ≤ ∏ v ∈ c, (1 + a v) := prod_nonneg fun v _ => by linarith [ha v]
    have hax := ha x
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a x) (sub_nonneg.mpr ih),
      mul_nonneg (mul_nonneg hax hax) hF]

omit [Fintype W] [DecidableEq W] in
private lemma prod_one_add_le_exp (c : Finset W) {a : W → ℝ} (ha : ∀ v, 0 ≤ a v) :
    ∏ v ∈ c, (1 + a v) ≤ Real.exp (∑ v ∈ c, a v) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun v _ => by linarith [ha v])
    (fun v _ => by linarith [Real.add_one_le_exp (a v)])

omit [Fintype W] in
private lemma double_bound (c1 c2 : Finset W) {a : W → ℝ} (ha : ∀ v, 0 ≤ a v) :
    ∑ p ∈ c1.powerset ×ˢ c2.powerset,
        (128 + (p.1.card : ℝ) + p.2.card) * ((∏ v ∈ p.1, a v) * ∏ v ∈ p.2, a v) ≤
      (128 + ((∑ v ∈ c1, a v) + ∑ v ∈ c2, a v)) *
        Real.exp ((∑ v ∈ c1, a v) + ∑ v ∈ c2, a v) := by
  rw [sum_product]
  have hsplit : ∀ E1 ∈ c1.powerset,
      ∑ E2 ∈ c2.powerset, (128 + (E1.card : ℝ) + E2.card) * ((∏ v ∈ E1, a v) * ∏ v ∈ E2, a v) =
        (128 * ∏ v ∈ E1, a v + (E1.card : ℝ) * ∏ v ∈ E1, a v) *
            (∑ E2 ∈ c2.powerset, ∏ v ∈ E2, a v) +
          (∏ v ∈ E1, a v) * ∑ E2 ∈ c2.powerset, (E2.card : ℝ) * ∏ v ∈ E2, a v := by
    intro E1 _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun E2 _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib, ← mul_sum,
    sum_powerset_prod, sum_powerset_prod]
  set F1 := ∏ v ∈ c1, (1 + a v)
  set F2 := ∏ v ∈ c2, (1 + a v)
  set S1 := ∑ v ∈ c1, a v
  set S2 := ∑ v ∈ c2, a v
  have g1 := sum_powerset_card_prod c1 ha
  have g2 := sum_powerset_card_prod c2 ha
  have hF1 : 0 ≤ F1 := prod_nonneg fun v _ => by linarith [ha v]
  have hF2 : 0 ≤ F2 := prod_nonneg fun v _ => by linarith [ha v]
  have hS1 : 0 ≤ S1 := sum_nonneg fun v _ => ha v
  have hS2 : 0 ≤ S2 := sum_nonneg fun v _ => ha v
  have e1 := prod_one_add_le_exp c1 ha
  have e2 := prod_one_add_le_exp c2 ha
  have hprod : F1 * F2 ≤ Real.exp (S1 + S2) := by
    rw [Real.exp_add]
    exact mul_le_mul e1 e2 hF2 (Real.exp_pos _).le
  have hG1 : 0 ≤ ∑ E ∈ c1.powerset, (E.card : ℝ) * ∏ v ∈ E, a v :=
    sum_nonneg fun E _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun v _ => ha v)
  calc (128 * F1 + ∑ E ∈ c1.powerset, (E.card : ℝ) * ∏ v ∈ E, a v) * F2 +
        F1 * ∑ E ∈ c2.powerset, (E.card : ℝ) * ∏ v ∈ E, a v
      ≤ (128 * F1 + S1 * F1) * F2 + F1 * (S2 * F2) := by
        gcongr
    _ = (128 + (S1 + S2)) * (F1 * F2) := by ring
    _ ≤ (128 + (S1 + S2)) * Real.exp (S1 + S2) :=
        mul_le_mul_of_nonneg_left hprod (by linarith)

private lemma cand_spec (Y A : Finset W) (hAY : A ⊆ Y) : ∃ c : Finset W,
    ∑ v ∈ c, 2 * price G Y v ≤ 2 * wC ∧
      ∀ B : Finset W, B ⊆ Y → IsIndep G B → A ⊆ B →
        (∀ hB : B.Nonempty, classMin G Y B hB ∈ A) → B \ A ⊆ c := by
  have hwC : (0 : ℝ) ≤ wC := by unfold wC; norm_num
  by_cases hA : A.Nonempty
  · set m := classMin G Y A hA with hm
    have hmA : m ∈ A := (classMin_spec Y A hA).1
    have hmY : m ∈ Y := hAY hmA
    refine ⟨(Y.filter fun v => ¬ G.Adj m v ∧
      islandNondeg G Y m ≤ islandNondeg G Y v).erase m, ?_, ?_⟩
    · set c := (Y.filter fun v => ¬ G.Adj m v ∧
        islandNondeg G Y m ≤ islandNondeg G Y v).erase m
      have hsub : c ⊆ (Y \ (G.neighborFinset m ∩ Y)).erase m := by
        intro v hv
        simp only [c, mem_erase, mem_filter] at hv
        simp only [mem_erase, mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hv.1, hv.2.1, fun h => hv.2.2.1 h.1⟩
      have hcard : c.card ≤ islandNondeg G Y m := by
        refine (card_le_card hsub).trans ?_
        have hmem : m ∈ Y \ (G.neighborFinset m ∩ Y) := by
          simp only [mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset,
            SimpleGraph.irrefl, false_and, not_false_eq_true, and_true]
          exact hmY
        rw [card_erase_of_mem hmem, card_sdiff_of_subset inter_subset_right]
        unfold islandNondeg
        omega
      have hD : (0 : ℝ) < (islandNondeg G Y m : ℝ) + 1 := by positivity
      calc ∑ v ∈ c, 2 * price G Y v
          ≤ ∑ v ∈ c, 2 * (wC / ((islandNondeg G Y m : ℝ) + 1)) := by
            refine sum_le_sum fun v hv => ?_
            simp only [c, mem_erase, mem_filter] at hv
            unfold price
            have : (islandNondeg G Y m : ℝ) ≤ islandNondeg G Y v := by exact_mod_cast hv.2.2.2
            have := div_le_div_of_nonneg_left hwC hD (by linarith : (islandNondeg G Y m : ℝ) + 1 ≤
              (islandNondeg G Y v : ℝ) + 1)
            linarith
        _ = c.card * (2 * (wC / ((islandNondeg G Y m : ℝ) + 1))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (islandNondeg G Y m : ℝ) * (2 * (wC / ((islandNondeg G Y m : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            exact mul_nonneg (by norm_num) (div_nonneg hwC hD.le)
        _ ≤ 2 * wC := by
            rw [← sub_nonneg]
            have : 2 * wC - (islandNondeg G Y m : ℝ) * (2 * (wC / ((islandNondeg G Y m : ℝ) + 1)))
                = 2 * wC / ((islandNondeg G Y m : ℝ) + 1) := by
              field_simp
              ring
            rw [this]
            exact div_nonneg (by linarith) hD.le
    · intro B hBY hBi hAB hmin v hv
      obtain ⟨hvB, hvA⟩ := mem_sdiff.mp hv
      have hBne : B.Nonempty := ⟨v, hvB⟩
      have hmB : classMin G Y B hBne = m := by
        rw [hm]
        exact (classMin_sub hAB hBne (hmin hBne) hA).symm
      have hspec := classMin_spec (G := G) Y B hBne
      rw [hmB] at hspec
      have hne : m ≠ v := fun h => hvA (h ▸ hmA)
      have hkey : key G Y m < key G Y v :=
        lt_of_le_of_ne (hspec.2 v hvB) fun h => hne (key_injective Y h)
      simp only [mem_erase, mem_filter]
      exact ⟨hne.symm, hBY hvB, hBi m (hAB hmA) v hvB, nondeg_le_of_key_lt hkey⟩
  · refine ⟨∅, by simp; unfold wC; norm_num, ?_⟩
    intro B _ _ _ hmin v hv
    exfalso
    exact hA ⟨_, hmin ⟨v, (mem_sdiff.mp hv).1⟩⟩

/-- `support:fiber`: `Σ_{u : R(u) = R} (1 + k(u)) w(u) ≤ B_* w(R)`. -/
theorem fiber (Y : Finset W) (R : Finset W × Finset W) :
    ∑ u : Finset W × Finset W with retained G Y u = R, (1 + (ksize u : ℝ)) * weight G q Y u ≤
      Bstar * weight G q Y R := by
  have hB : 0 ≤ Bstar := by linarith [Bstar_ge]
  by_cases hRv : Valid G Y R
  swap
  · have hz : ∀ u ∈ (univ.filter fun u : Finset W × Finset W => retained G Y u = R),
        (1 + (ksize u : ℝ)) * weight G q Y u = 0 := by
      intro u hu
      have hu' := (mem_filter.mp hu).2
      have : ¬ Valid G Y u := fun hv => hRv (hu' ▸ retained_valid hv)
      simp [weight, this]
    rw [sum_congr rfl hz, sum_const_zero]
    exact mul_nonneg hB (weight_nonneg _ _)
  obtain ⟨c1, hc1, hc1'⟩ := cand_spec (G := G) Y R.1 hRv.1
  obtain ⟨c2, hc2, hc2'⟩ := cand_spec (G := G) Y R.2 hRv.2.1
  set a : W → ℝ := fun v => 2 * price G Y v with ha_def
  have ha : ∀ v, 0 ≤ a v := fun v => mul_nonneg (by norm_num) (price_nonneg Y v)
  have hwR := weight_nonneg (G := G) (q := q) Y R
  set T := (univ.filter fun u : Finset W × Finset W => retained G Y u = R) with hT
  set φ : Finset W × Finset W → Finset W × Finset W := fun u => (u.1 \ R.1, u.2 \ R.2) with hφ
  set g : Finset W × Finset W → ℝ := fun p =>
    (128 + (p.1.card : ℝ) + p.2.card) * ((∏ v ∈ p.1, a v) * ∏ v ∈ p.2, a v) * weight G q Y R
    with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (prod_nonneg fun v _ => ha v) (prod_nonneg fun v _ => ha v))) hwR
  -- step 1: restrict to valid supports
  have h1 : ∑ u ∈ T, (1 + (ksize u : ℝ)) * weight G q Y u =
      ∑ u ∈ T.filter (Valid G Y), (1 + (ksize u : ℝ)) * weight G q Y u := by
    refine (sum_filter_of_ne fun u _ hne => ?_).symm
    by_contra hv
    exact hne (by simp [weight, hv])
  -- step 2: termwise bound
  have h2 : ∀ u ∈ T.filter (Valid G Y), (1 + (ksize u : ℝ)) * weight G q Y u ≤ g (φ u) := by
    intro u hu
    obtain ⟨huT, hv⟩ := mem_filter.mp hu
    have hRu : retained G Y u = R := (mem_filter.mp huT).2
    have hw := weight_retained (q := q) hv
    rw [hRu] at hw
    have hc := retained_card (G := G) Y hv.2.2.1
    rw [hRu] at hc
    obtain ⟨s1, s2⟩ := retained_subset (G := G) Y u
    rw [hRu] at s1 s2
    have k1 := card_sdiff_add_card_eq_card s1
    have k2 := card_sdiff_add_card_eq_card s2
    unfold ksize at hc
    have hexp : ksize u - 127 = (u.1 \ R.1).card + (u.2 \ R.2).card := by
      unfold ksize; omega
    have hlin : (1 + (ksize u : ℝ)) ≤ 128 + ((u.1 \ R.1).card : ℝ) + (u.2 \ R.2).card := by
      have : 1 + ksize u ≤ 128 + (u.1 \ R.1).card + (u.2 \ R.2).card := by unfold ksize; omega
      exact_mod_cast this
    rw [hw, hexp]
    simp only [hg, hφ, ha_def]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
    have hP : 0 ≤ (2 : ℝ) ^ ((u.1 \ R.1).card + (u.2 \ R.2).card) *
        ((∏ v ∈ u.1 \ R.1, price G Y v) * ∏ v ∈ u.2 \ R.2, price G Y v) * weight G q Y R :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun v _ => price_nonneg Y v)
        (prod_nonneg fun v _ => price_nonneg Y v))) hwR
    calc (1 + (ksize u : ℝ)) * ((2 : ℝ) ^ ((u.1 \ R.1).card + (u.2 \ R.2).card) *
          ((∏ v ∈ u.1 \ R.1, price G Y v) * ∏ v ∈ u.2 \ R.2, price G Y v) * weight G q Y R)
        ≤ (128 + ((u.1 \ R.1).card : ℝ) + (u.2 \ R.2).card) *
          ((2 : ℝ) ^ ((u.1 \ R.1).card + (u.2 \ R.2).card) *
          ((∏ v ∈ u.1 \ R.1, price G Y v) * ∏ v ∈ u.2 \ R.2, price G Y v) * weight G q Y R) :=
          mul_le_mul_of_nonneg_right hlin hP
      _ = _ := by rw [pow_add]; ring
  -- step 3: injectivity
  have hinj : Set.InjOn φ (T.filter (Valid G Y)) := by
    intro u hu u' hu' h
    have hRu : retained G Y u = R := (mem_filter.mp (mem_filter.mp hu).1).2
    have hRu' : retained G Y u' = R := (mem_filter.mp (mem_filter.mp hu').1).2
    obtain ⟨s1, s2⟩ := retained_subset (G := G) Y u
    obtain ⟨s1', s2'⟩ := retained_subset (G := G) Y u'
    rw [hRu] at s1 s2
    rw [hRu'] at s1' s2'
    have e1 : u.1 \ R.1 = u'.1 \ R.1 := congrArg Prod.fst h
    have e2 : u.2 \ R.2 = u'.2 \ R.2 := congrArg Prod.snd h
    refine Prod.ext ?_ ?_
    · rw [← sdiff_union_of_subset s1, ← sdiff_union_of_subset s1', e1]
    · rw [← sdiff_union_of_subset s2, ← sdiff_union_of_subset s2', e2]
  -- step 4: image inside the candidate box
  have himg : (T.filter (Valid G Y)).image φ ⊆ c1.powerset ×ˢ c2.powerset := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨huT, hv⟩ := mem_filter.mp hu
    have hRu : retained G Y u = R := (mem_filter.mp huT).2
    obtain ⟨s1, s2⟩ := retained_subset (G := G) Y u
    obtain ⟨m1, m2⟩ := minima_retained (G := G) Y u
    rw [hRu] at s1 s2 m1 m2
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨hc1' u.1 hv.1 hv.2.2.2.1 s1 m1, hc2' u.2 hv.2.1 hv.2.2.2.2 s2 m2⟩
  have hS : (∑ v ∈ c1, a v) + ∑ v ∈ c2, a v ≤ 4 * wC := by
    simp only [ha_def]; linarith
  have hS0 : 0 ≤ (∑ v ∈ c1, a v) + ∑ v ∈ c2, a v :=
    add_nonneg (sum_nonneg fun v _ => ha v) (sum_nonneg fun v _ => ha v)
  calc ∑ u ∈ T, (1 + (ksize u : ℝ)) * weight G q Y u
      = ∑ u ∈ T.filter (Valid G Y), (1 + (ksize u : ℝ)) * weight G q Y u := h1
    _ ≤ ∑ u ∈ T.filter (Valid G Y), g (φ u) := sum_le_sum h2
    _ = ∑ p ∈ (T.filter (Valid G Y)).image φ, g p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ c1.powerset ×ˢ c2.powerset, g p :=
        sum_le_sum_of_subset_of_nonneg himg fun p _ _ => hg0 p
    _ = (∑ p ∈ c1.powerset ×ˢ c2.powerset,
          (128 + (p.1.card : ℝ) + p.2.card) * ((∏ v ∈ p.1, a v) * ∏ v ∈ p.2, a v)) *
          weight G q Y R := by rw [sum_mul]
    _ ≤ ((128 + ((∑ v ∈ c1, a v) + ∑ v ∈ c2, a v)) *
          Real.exp ((∑ v ∈ c1, a v) + ∑ v ∈ c2, a v)) * weight G q Y R :=
        mul_le_mul_of_nonneg_right (double_bound c1 c2 ha) hwR
    _ ≤ Bstar * weight G q Y R := by
        apply mul_le_mul_of_nonneg_right _ hwR
        unfold Bstar
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hS) (Real.exp_pos _).le
          (by unfold wC; norm_num)

end

end Endpoint.External.JointSupport
