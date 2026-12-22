import Endpoint.External.CompressionAnchor

/-! # `eq:rare` on an exact support family

Within the completions of a fixed labelled support, at most a quarter have
`K ≥ 16 (h + 1)`, where `h` is the number of light vacancies. Recolouring a
donor row to an occupied or heavy name off the pair raises `h` by one and
keeps the support; the anchor count bounds the number of such switches from
below, and the inverse picks a row that is no longer a light singleton and a
vacant light name.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- In the event `16 (h + 1) ≤ K` of a dense island, `K ≤ 6 d`. -/
theorem K_small {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x : V → C} (hx : x ∈ Ω G L)
    (h : 16 * ((vacancies P L x).card + 1) ≤ K P L x) : K P L x ≤ 6 * d := by
  have := hd.K_bound hx
  omega

/-- Double counting with integer scale factors. -/
private lemma dc {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] (A B M N : ℕ)
    (hm : ∀ a ∈ s, M ≤ A * (t.filter fun b => r a b).card)
    (hn : ∀ b ∈ t, B * (s.filter fun a => r a b).card ≤ N) :
    s.card * M * B ≤ t.card * N * A := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t) (r := r)
  simp only [bipartiteAbove, bipartiteBelow] at h
  calc s.card * M * B = (∑ _a ∈ s, M) * B := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ a ∈ s, A * (t.filter fun b => r a b).card) * B :=
        Nat.mul_le_mul_right _ (sum_le_sum hm)
    _ = A * ∑ b ∈ t, B * (s.filter fun a => r a b).card := by
        rw [← mul_sum, ← mul_sum, ← h]; ring
    _ ≤ A * ∑ _b ∈ t, N := Nat.mul_le_mul_left _ (sum_le_sum hn)
    _ = t.card * N * A := by rw [sum_const, smul_eq_mul]; ring

/-- The switches at `x`: a donor row and a legal new name off the old name,
the light vacancies and the pair. -/
private def switches (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (L : V → Finset C) (p : Finset C) (x : V → C) : Finset (Σ _ : V, C) :=
  (donors P L x p).sigma fun z => avail G L x z \ insert (x z) (vacancies P L x ∪ p)

/-- The images of the switches at `x`. -/
private def images (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (L : V → Finset C) (p : Finset C) (x : V → C) : Finset (V → C) :=
  (switches G P L p x).image fun zc => recolor x zc.1 zc.2

omit [DecidableEq V] in
private lemma mem_users {x : V → C} {c : C} {v : V} : v ∈ users x c ↔ x v = c := by
  unfold users
  rw [mem_filter]
  simp

omit [DecidableEq V] in
private lemma mem_switches {P p : Finset C} {x : V → C} {z : V} {c : C} :
    (⟨z, c⟩ : Σ _ : V, C) ∈ switches G P L p x ↔
      z ∈ donors P L x p ∧ c ∈ avail G L x z ∧ c ≠ x z ∧ c ∉ vacancies P L x ∧ c ∉ p := by
  simp only [switches, mem_sigma, mem_sdiff, mem_insert, mem_union, not_or]

private lemma vac_recolor {P p : Finset C} {x : V → C} {z : V} {c : C}
    (hz : z ∈ donors P L x p) (hc : c ≠ x z) (hcv : c ∉ vacancies P L x) :
    vacancies P L (recolor x z c) = insert (x z) (vacancies P L x) := by
  have hlight : x z ∈ light P L := (mem_filter.mp (mem_filter.mp hz).1).2.1
  ext e
  simp only [vacancies, occupied, mem_sdiff, mem_insert, mem_image, mem_univ, true_and] at hcv ⊢
  by_cases he : e = x z
  · subst he
    simp only [true_or, iff_true]
    refine ⟨hlight, ?_⟩
    rintro ⟨w, hw⟩
    by_cases hwz : w = z
    · subst hwz
      simp [recolor] at hw
      exact hc hw
    · simp only [recolor, Function.update_of_ne hwz] at hw
      exact hwz (donor_unique hz hw)
  · simp only [he, false_or]
    by_cases hec : e = c
    · subst hec
      constructor
      · rintro ⟨_, h⟩
        exact absurd ⟨z, by simp [recolor]⟩ h
      · intro h
        exact absurd h hcv
    · have : (∃ w, recolor x z c w = e) ↔ ∃ w, x w = e := by
        constructor
        · rintro ⟨w, hw⟩
          by_cases hwz : w = z
          · subst hwz
            simp [recolor] at hw
            exact absurd hw.symm hec
          · exact ⟨w, by simpa [recolor, hwz] using hw⟩
        · rintro ⟨w, hw⟩
          have hwz : w ≠ z := by
            rintro rfl
            exact he hw.symm
          exact ⟨w, by simp [recolor, hwz, hw]⟩
      rw [this]

private lemma not_single {P : Finset C} {x : V → C} {z : V} {c : C}
    (hc : c ≠ x z) (hcv : c ∉ vacancies P L x) :
    z ∉ singles P L (recolor x z c) := by
  intro hs
  obtain ⟨-, hl, h1⟩ := mem_filter.mp hs
  have hyz : recolor x z c z = c := by simp [recolor]
  rw [hyz] at hl h1
  have hocc : c ∈ occupied x := by
    by_contra hno
    exact hcv (mem_sdiff.mpr ⟨hl, hno⟩)
  obtain ⟨w, -, hw⟩ := mem_image.mp hocc
  have hwz : w ≠ z := by
    rintro rfl
    exact hc hw.symm
  obtain ⟨u, hu⟩ := card_eq_one.mp h1
  have h₁ : z ∈ users (recolor x z c) c := by simp [mem_users, recolor]
  have h₂ : w ∈ users (recolor x z c) c := by
    simp [mem_users, recolor, Function.update_of_ne hwz, hw]
  rw [hu, mem_singleton] at h₁ h₂
  exact hwz (h₂.trans h₁.symm)

private lemma exact_recolor {a b : C} {A B : Finset V} {x : V → C} {z : V} {c : C}
    (hx : x ∈ exact G L a b A B) (hc : c ∈ avail G L x z)
    (hxz : x z ∉ ({a, b} : Finset C)) (hcp : c ∉ ({a, b} : Finset C)) :
    recolor x z c ∈ exact G L a b A B := by
  obtain ⟨hΩ, hA, hB⟩ := mem_filter.mp hx
  simp only [mem_insert, mem_singleton, not_or] at hxz hcp
  refine mem_filter.mpr ⟨recolor_mem_Ω hΩ hc, ?_, ?_⟩
  · rw [← hA]
    ext w
    by_cases hw : w = z
    · subst hw
      simp [mem_users, recolor, hxz.1, hcp.1]
    · simp [mem_users, recolor, Function.update_of_ne hw]
  · rw [← hB]
    ext w
    by_cases hw : w = z
    · subst hw
      simp [mem_users, recolor, hxz.2, hcp.2]
    · simp [mem_users, recolor, Function.update_of_ne hw]

omit [DecidableEq V] in
private lemma switches_card (P p : Finset C) (hp : p.card ≤ 2) (x : V → C) :
    ∑ r ∈ donors P L x p, ((avail G L x r).card - 2) ≤
      (switches G P L p x).card + (donors P L x p).card * ((vacancies P L x).card + 1) := by
  calc ∑ r ∈ donors P L x p, ((avail G L x r).card - 2)
      ≤ ∑ r ∈ donors P L x p, ((avail G L x r \
          insert (x r) (vacancies P L x ∪ p)).card + ((vacancies P L x).card + 1)) := by
        apply sum_le_sum
        intro r _
        have h1 := card_le_card_sdiff_add_card (s := avail G L x r)
          (t := insert (x r) (vacancies P L x ∪ p))
        have h2 := card_insert_le (x r) (vacancies P L x ∪ p)
        have h3 := card_union_le (vacancies P L x) p
        omega
    _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, switches, card_sigma]

private lemma images_card (P p : Finset C) (x : V → C) :
    (images G P L p x).card = (switches G P L p x).card := by
  apply card_image_of_injOn
  rintro ⟨z, c⟩ h ⟨z', c'⟩ h' heq
  simp only [mem_coe] at h h'
  have hc : c ≠ x z := (mem_switches.mp h).2.2.1
  simp only at heq
  have hzz : z = z' := by
    by_contra hne
    have := congrFun heq z
    simp only [recolor, Function.update_self, Function.update_of_ne hne] at this
    exact hc this
  subst hzz
  have := congrFun heq z
  simp only [recolor, Function.update_self] at this
  subst this
  rfl

private lemma K_succ {P : Finset C} {d : ℕ} (hd : Dense G P L d) {x y : V → C}
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (hh : (vacancies P L y).card = (vacancies P L x).card + 1) :
    K P L y = K P L x + 1 := by
  have h1 := K_identity P L x hd.subset ((mem_Ω_iff G L x).mp hx).1
  have h2 := K_identity P L y hd.subset ((mem_Ω_iff G L y).mp hy).1
  omega

/-- The images of a switch keep the exact support and raise `h` by one. -/
private lemma images_spec {a b : C} {A B : Finset V} {P : Finset C} {x y : V → C}
    (hx : x ∈ exact G L a b A B) (hy : y ∈ images G P L {a, b} x) :
    y ∈ exact G L a b A B ∧
      (vacancies P L y).card = (vacancies P L x).card + 1 := by
  obtain ⟨⟨z, c⟩, hzc, rfl⟩ := mem_image.mp hy
  obtain ⟨hz, hca, hcz, hcv, hcp⟩ := mem_switches.mp hzc
  refine ⟨exact_recolor hx hca (mem_filter.mp hz).2 hcp, ?_⟩
  rw [vac_recolor hz hcz hcv, card_insert_of_notMem]
  intro hm
  exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨z, mem_univ _, rfl⟩)

/-- The inverse: a row that is no longer a light singleton and a vacant light
name. -/
private lemma preimages_subset {P p : Finset C} (S : Finset (V → C)) (y : V → C) :
    S.filter (fun x => y ∈ images G P L p x) ⊆
      ((univ \ singles P L y) ×ˢ vacancies P L y).image
        fun ze => recolor y ze.1 ze.2 := by
  intro x hx
  obtain ⟨-, hy⟩ := mem_filter.mp hx
  obtain ⟨⟨z, c⟩, hzc, rfl⟩ := mem_image.mp hy
  obtain ⟨hz, -, hcz, hcv, -⟩ := mem_switches.mp hzc
  refine mem_image.mpr ⟨(z, x z), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_sdiff.mpr ⟨mem_univ _, not_single hcz hcv⟩
  · rw [vac_recolor hz hcz hcv]
    exact mem_insert_self _ _
  · simp [recolor]

/-- One slice `K = k` of the event: the switch argument. -/
private lemma rare_slice {P : Finset C} {d : ℕ} (hd : Dense G P L d) {a b : C}
    (A B : Finset V) (k : ℕ) :
    4 * (((exact G L a b A B).filter fun x =>
        16 * ((vacancies P L x).card + 1) ≤ K P L x).filter fun x => K P L x = k).card ≤
      ((exact G L a b A B).filter fun y => K P L y = k + 1).card := by
  set F := exact G L a b A B with hF
  set S := ((F.filter fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x).filter
    fun x => K P L x = k) with hS
  set T := F.filter fun y => K P L y = k + 1 with hT
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
  · rw [hSe]
    simp
  have hmemS : ∀ x ∈ S, x ∈ F ∧ x ∈ Ω G L ∧
      16 * ((vacancies P L x).card + 1) ≤ k ∧ K P L x = k := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    obtain ⟨hx3, hx4⟩ := mem_filter.mp hx1
    exact ⟨hx3, (mem_filter.mp hx3).1, hx2 ▸ hx4, hx2⟩
  obtain ⟨-, hΩ₀, h16₀, hK₀⟩ := hmemS x₀ hx₀
  have hk16 : 16 ≤ k := by omega
  have hk6 : k ≤ 6 * d := hK₀ ▸ K_small hd hΩ₀ (hK₀ ▸ h16₀)
  have hp : ({a, b} : Finset C).card ≤ 2 := card_le_two
  have hq := hd.small
  have hq' := hd.large
  have hout : ∀ x ∈ S, 28 * P.card * k ≤
      100 * (T.filter fun y => y ∈ images G P L {a, b} x).card := by
    intro x hx
    obtain ⟨hxF, hxΩ, h16, hK⟩ := hmemS x hx
    have hsub : images G P L {a, b} x ⊆ T := by
      intro y hy
      obtain ⟨hyF, hyh⟩ := images_spec hxF hy
      exact mem_filter.mpr ⟨hyF, by rw [K_succ hd hxΩ (mem_filter.mp hyF).1 hyh, hK]⟩
    rw [filter_mem_eq_inter, inter_eq_right.mpr hsub, images_card]
    have h1 := anchor_count hd hxΩ {a, b} hp (hK ▸ hk6)
    have h2 := switches_card (G := G) (L := L) P {a, b} hp x
    have h3 : (donors P L x {a, b}).card ≤ P.card + d := (card_le_univ _).trans hd.upper
    rw [hK] at h1
    have e1 := Nat.mul_le_mul h3 h16
    have e2 := Nat.mul_le_mul_right k hq
    nlinarith
  have hin : ∀ y ∈ T, 16 * (S.filter fun x => y ∈ images G P L {a, b} x).card ≤
      2 * (k + 1) * k := by
    intro y hy
    obtain ⟨hyF, hyK⟩ := mem_filter.mp hy
    have hyΩ := (mem_filter.mp hyF).1
    rcases (S.filter fun x => y ∈ images G P L {a, b} x).eq_empty_or_nonempty with he | ⟨x₁, hx₁⟩
    · rw [he]
      simp
    obtain ⟨hx₁S, hyx₁⟩ := mem_filter.mp hx₁
    obtain ⟨hx₁F, -, h16₁, -⟩ := hmemS x₁ hx₁S
    have hyh := (images_spec hx₁F hyx₁).2
    have hc := (card_le_card (preimages_subset (G := G) (P := P) (L := L) (p := {a, b}) S y)).trans card_image_le
    rw [card_product, card_sdiff_of_subset (subset_univ _), card_univ] at hc
    have hsing := singles_count P L y
      (occupied_subset P L y hd.subset ((mem_Ω_iff G L y).mp hyΩ).1)
    rw [hyK] at hsing
    have hU : Fintype.card V - (singles P L y).card ≤ 2 * (k + 1) := by omega
    have h16' : 16 * (vacancies P L y).card ≤ k := by omega
    calc 16 * (S.filter fun x => y ∈ images G P L {a, b} x).card
        ≤ 16 * ((Fintype.card V - (singles P L y).card) * (vacancies P L y).card) :=
          Nat.mul_le_mul_left _ hc
      _ ≤ 16 * (2 * (k + 1) * (vacancies P L y).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hU)
      _ = 2 * (k + 1) * (16 * (vacancies P L y).card) := by ring
      _ ≤ 2 * (k + 1) * k := Nat.mul_le_mul_left _ h16'
  have hdc := dc S T (fun x y => y ∈ images G P L {a, b} x) 100 16
    (28 * P.card * k) (2 * (k + 1) * k) hout hin
  have e : (S.card * 448 * P.card) * k ≤ (T.card * 200 * (k + 1)) * k := by
    calc (S.card * 448 * P.card) * k = S.card * (28 * P.card * k) * 16 := by ring
      _ ≤ T.card * (2 * (k + 1) * k) * 100 := hdc
      _ = (T.card * 200 * (k + 1)) * k := by ring
  have e2 := Nat.le_of_mul_le_mul_right e (by omega : 0 < k)
  have e3 : 1000 * (k + 1) ≤ 7 * P.card := by omega
  have e4 : (4 * S.card) * (112000 * P.card) ≤ T.card * (112000 * P.card) := by
    calc (4 * S.card) * (112000 * P.card) = 1000 * (S.card * 448 * P.card) := by ring
      _ ≤ 1000 * (T.card * 200 * (k + 1)) := Nat.mul_le_mul_left _ e2
      _ = 200 * T.card * (1000 * (k + 1)) := by ring
      _ ≤ 200 * T.card * (7 * P.card) := Nat.mul_le_mul_left _ e3
      _ ≤ T.card * (112000 * P.card) := by nlinarith
  exact Nat.le_of_mul_le_mul_right e4 (by omega)

/-- Equation `eq:rare` (first estimate, unit weights, exact supports). -/
theorem rare {P : Finset C} {d : ℕ} (hd : Dense G P L d) {a b : C} (_hab : a ≠ b)
    (A B : Finset V) :
    4 * ((exact G L a b A B).filter
      fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x).card ≤
        (exact G L a b A B).card := by
  set F := exact G L a b A B with hF
  set Ev := F.filter fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x with hEv
  rw [card_eq_sum_card_image (K P L) Ev, mul_sum]
  calc ∑ k ∈ Ev.image (K P L), 4 * (Ev.filter fun x => K P L x = k).card
      ≤ ∑ k ∈ Ev.image (K P L), (F.filter fun y => K P L y = k + 1).card :=
        sum_le_sum fun k _ => rare_slice hd A B k
    _ = ((Ev.image (K P L)).biUnion fun k => F.filter fun y => K P L y = k + 1).card := by
        rw [card_biUnion]
        intro k _ k' _ hne
        exact disjoint_filter.mpr fun y _ h1 h2 => hne (by omega)
    _ ≤ F.card := card_le_card (biUnion_subset.mpr fun k _ => filter_subset _ _)

end Endpoint.External.Compression
