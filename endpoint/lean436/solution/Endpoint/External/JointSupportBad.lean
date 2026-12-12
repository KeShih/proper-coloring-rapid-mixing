import Endpoint.External.JointSupportFinal

/-! # Neighbourhood multiplicities and `eq:badmass`

Fix a vertex `v` and the pair `p = (a, b)`. For each block (island or
singleton) let `T_Y` count the users of `p` in `N(v) ∩ Y`; their sum is
`pairUsers G a b v x`. Expanding `∏_Y (1 + (e^{T_Y} - 1))` and applying
`eq:support` jointly (`Endpoint.Explore.Joint.exp_bound` on `joint_instance`)
gives `∫ exp(Σ_Y T_Y) dν'_p ≤ exp(C' Σ_Y |N(v) ∩ Y| / q) ≤ e^{C'}`
(`multiplicity_moment`); the island part uses `e^T - 1 ≤ T e^{|z|}` and
`eq:moment` (`island_exp`), the singleton part `γ_s ≥ η/2` (`gamma_lower`).
Markov's inequality gives the tail (`multiplicity_tail`).

`eq:badmass`: with `10 a ≤ min_s a_s` and `Sb ⊆ S`, the event `𝓑` of
`eq:bad` (`badSet`) has `ν`-mass at most the floor failures on `Sb` plus,
for each of the `q` pairs `(c, c+1 mod q)`, the multiplicity tail and the
transfer error `‖ν'_p - ν‖₁ ≤ errBound` (`badmass`). The bound `n^{-r}` then
follows from `eq:floors`, `eq:block` and `eq:regime` in the integration.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- The number of users of the pair in `N(v)`. -/
def pairUsers (a b : ℕ) (v : W) (x : W → ℕ) : ℕ :=
  ((G.neighborFinset v).filter fun u => x u = a ∨ x u = b).card

/-- `M_v^0`: the largest multiplicity of a colour of `[q]` in `N(v)`. -/
def maxMult (v : W) (x : W → ℕ) : ℕ :=
  (range q).sup fun c => ((G.neighborFinset v).filter fun u => x u = c).card

/-- The bad event `𝓑` of `eq:bad` for the sites `Sb`, with constants `a', b'`. -/
def badSet (Sb : Finset W) (a' b' : ℝ) : Finset (St G q) :=
  univ.filter fun x => ∃ i ∈ Sb,
    (palette G q x.1 i : ℝ) < 10 * a' * q ∨ b' * q / 10 < (maxMult G q i x.1 : ℝ)

variable {G q}

/-- The constant `C'` of the multiplicity moment. -/
def Cmult (D : Data G q) : ℝ :=
  max (D0 D * momentB 1) (2 * (Real.exp 1 - 1) * max (2 / (D.c * D.F.η)) (1 / D.aMin))

variable (D : Data G q)

/-- `γ_s ≥ η/2` on the singletons. -/
theorem gamma_lower {s : W} (hs : s ∈ D.F.S) : D.F.η / 2 ≤ D.F.gamma s := by
  have hη := D.F.ηpos
  have hη2 := D.F.ηsmall
  unfold Fine.Setting.gamma
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]; linarith
  · have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have key : (((univ : Finset (Fin D.F.N)).sup fun i => Fine.degIn G (D.F.Y i) s : ℕ) : ℝ) ≤
        (1 - D.F.η / 2) * q := by
      rcases (univ : Finset (Fin D.F.N)).eq_empty_or_nonempty with h | h
      · rw [h, Finset.sup_empty]
        have : (0:ℝ) ≤ (1 - D.F.η / 2) * q := mul_nonneg (by linarith) hq'.le
        simpa using this
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ h (fun i => Fine.degIn G (D.F.Y i) s)
        rw [hi]; exact (D.F.attach i s hs).le
    have : (((univ : Finset (Fin D.F.N)).sup fun i => Fine.degIn G (D.F.Y i) s : ℕ) : ℝ) / q ≤
        1 - D.F.η / 2 := by
      rw [div_le_iff₀ hq']; exact key
    linarith

/-- The island contribution: `Σ_z D₀ w(z) (e^{|z ∩ N(v)|} - 1) ≤ D₀ B₁ |N(v) ∩ Y| / q`. -/
theorem island_exp (hS : Scale D) (i : Fin D.F.N) (v : W) :
    ∑ z : Finset W × Finset W, D0 D * weight G q (D.F.Y i) z *
        (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤
      D0 D * momentB 1 * (G.neighborFinset v ∩ D.F.Y i).card / q := by
  have hq : 0 < q := by have := hS.q_large; omega
  have hY : ((D.F.Y i).card : ℝ) ≤ 2 * q := by
    have := D.F.size_hi i; have := D.F.ηsmall; have := D.F.ηpos; nlinarith
  have hD0 : 0 ≤ D0 D := le_trans zero_le_one (D0_spec D).2
  set A := G.neighborFinset v ∩ D.F.Y i with hA
  -- pointwise: `w(z) (e^k - 1) ≤ w(z) k e^{|z|}` with `k = Σ_{u ∈ N(v) ∩ Y} 1_{u ∈ z}`
  have hpt : ∀ z : Finset W × Finset W, weight G q (D.F.Y i) z *
      (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤
      ∑ u ∈ A, (if u ∈ z.1 ∪ z.2 then
        Real.exp (1 * (ksize z : ℝ)) * weight G q (D.F.Y i) z else 0) := by
    intro z
    by_cases hv : Valid G (D.F.Y i) z
    · have hset : (z.1 ∪ z.2) ∩ G.neighborFinset v = A.filter (· ∈ z.1 ∪ z.2) := by
        ext u
        simp only [mem_inter, mem_filter, hA]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h2, ?_⟩, h1⟩
          rcases mem_union.mp h1 with h | h
          · exact hv.1 h
          · exact hv.2.1 h
        · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨h1, h2⟩
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← hset]
      set k := ((z.1 ∪ z.2) ∩ G.neighborFinset v).card
      have hk : (k : ℝ) ≤ ksize z := by
        have : k ≤ ksize z := by
          unfold ksize
          exact (card_le_card inter_subset_left).trans (card_union_le _ _)
        exact_mod_cast this
      have hw := weight_nonneg (G := G) (q := q) (D.F.Y i) z
      have h1 : Real.exp k - 1 ≤ k * Real.exp k := by
        have := Real.add_one_le_exp (-(k:ℝ))
        have he := Real.exp_pos (k:ℝ)
        have : Real.exp (-(k:ℝ)) * Real.exp k = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      have h2 : Real.exp (k:ℝ) ≤ Real.exp (1 * (ksize z : ℝ)) := by
        rw [one_mul]; exact Real.exp_le_exp.mpr hk
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
      calc weight G q (D.F.Y i) z * (Real.exp k - 1)
          ≤ weight G q (D.F.Y i) z * (k * Real.exp k) := mul_le_mul_of_nonneg_left h1 hw
        _ ≤ weight G q (D.F.Y i) z * (k * Real.exp (1 * (ksize z : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hk0) hw
        _ = _ := by ring
    · simp [weight, hv]
  calc ∑ z : Finset W × Finset W, D0 D * weight G q (D.F.Y i) z *
        (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1)
      = D0 D * ∑ z : Finset W × Finset W, weight G q (D.F.Y i) z *
        (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ D0 D * ∑ z : Finset W × Finset W, ∑ u ∈ A, (if u ∈ z.1 ∪ z.2 then
        Real.exp (1 * (ksize z : ℝ)) * weight G q (D.F.Y i) z else 0) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hpt z) hD0
    _ = D0 D * ∑ u ∈ A, ∑ z : Finset W × Finset W with u ∈ z.1 ∪ z.2,
        Real.exp (1 * (ksize z : ℝ)) * weight G q (D.F.Y i) z := by
        rw [sum_comm]; congr 1; exact sum_congr rfl fun u _ => (sum_filter _ _).symm
    _ ≤ D0 D * ∑ u ∈ A, momentB 1 / q :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => moment_hit (D.F.Y i) hq hY 1 u) hD0
    _ = D0 D * momentB 1 * A.card / q := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- The vertex set of a block: the island `Y_i`, or the singleton `{s}`. -/
private def blockSet : Fin D.F.N ⊕ W → Finset W
  | Sum.inl i => D.F.Y i
  | Sum.inr s => {s}

private theorem blockSet_disj :
    (↑(blocks D) : Set (Fin D.F.N ⊕ W)).PairwiseDisjoint (blockSet D) := by
  intro k hk l hl hkl
  simp only [Function.onFun]
  rcases k with i | s <;> rcases l with j | t
  · exact D.F.disjoint i j (fun h => hkl (by rw [h]))
  · have ht : t ∈ D.F.S := by simpa [blocks] using hl
    simp only [blockSet, disjoint_singleton_right]
    exact fun h => disjoint_left.mp (D.F.singles i) h ht
  · have hs : s ∈ D.F.S := by simpa [blocks] using hk
    simp only [blockSet, disjoint_singleton_left]
    exact fun h => disjoint_left.mp (D.F.singles j) h hs
  · simp only [blockSet, disjoint_singleton]
    exact fun h => hkl (by rw [h])

/-- The blocks partition the sites. -/
private theorem sum_blocks_card (A : Finset W) :
    ∑ k ∈ blocks D, (A ∩ blockSet D k).card = A.card := by
  rw [← card_biUnion]
  · congr 1
    ext u
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨k, -, hu, -⟩; exact hu
    · intro hu
      rcases D.F.cover u with h | ⟨i, h⟩
      · exact ⟨Sum.inr u, by simpa [blocks] using h, hu, by simp [blockSet]⟩
      · exact ⟨Sum.inl i, by simp [blocks], hu, h⟩
  · intro k hk l hl hkl
    exact Disjoint.mono inter_subset_right inter_subset_right (blockSet_disj D hk hl hkl)

private theorem label_inter (a b : ℕ) (v : W) (x : W → ℕ) (k : Fin D.F.N ⊕ W) :
    ((blockLabel D a b k x).1 ∪ (blockLabel D a b k x).2) ∩ G.neighborFinset v =
      (G.neighborFinset v).filter (fun u => x u = a ∨ x u = b) ∩ blockSet D k := by
  rcases k with i | s <;> ext u <;> simp [blockLabel, blockSet, supp] <;> tauto

private theorem singleFactor_upper (hq : 0 < q) {s : W} (hs : s ∈ D.F.S) :
    singleFactor D s ≤ max (2 / (D.c * D.F.η)) (1 / D.aMin) / q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hη := D.F.ηpos
  have hc := D.c_pos
  unfold singleFactor
  split_ifs with hl
  · have hg := gamma_lower D hs
    have h1 : 1 / (D.c * D.F.gamma s * q) = (1 / (D.c * D.F.gamma s)) / q := by
      rw [div_div]
    rw [h1]
    apply div_le_div_of_nonneg_right _ hq'.le
    refine le_trans ?_ (le_max_left _ _)
    have h2 : 2 / (D.c * D.F.η) = 1 / (D.c * (D.F.η / 2)) := by field_simp
    rw [h2]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hg hc.le)
  · have h1 : 1 / roundFloor D s = (1 / D.floor s) / q := by
      unfold roundFloor; rw [div_div]
    rw [h1]
    apply div_le_div_of_nonneg_right _ hq'.le
    refine le_trans ?_ (le_max_right _ _)
    exact one_div_le_one_div_of_le D.aMin_pos (D.aMin_le_floor s)

private theorem Cmult_nonneg : 0 ≤ Cmult D :=
  le_trans (mul_nonneg (le_trans zero_le_one (D0_spec D).2) (momentB_nonneg 1)) (le_max_left _ _)

/-- The singleton contribution: `Σ_z b_s(z) (e^{|z ∩ N(v)|} - 1) ≤ C' |N(v) ∩ {s}| / q`. -/
private theorem single_block (hq : 0 < q) {s : W} (hs : s ∈ D.F.S) (v : W) :
    ∑ z : Finset W × Finset W, blockBound D (Sum.inr s) z *
        (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤
      Cmult D * (G.neighborFinset v ∩ {s}).card / q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  by_cases hadj : s ∈ G.neighborFinset v
  · have hpt : ∀ z : Finset W × Finset W, blockBound D (Sum.inr s) z *
        (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤
        (if z = ({s}, ∅) then singleFactor D s * (Real.exp 1 - 1) else 0) +
        (if z = (∅, {s}) then singleFactor D s * (Real.exp 1 - 1) else 0) := by
      intro z
      by_cases h0 : z = (∅, ∅)
      · subst h0; simp [blockBound]
      by_cases h1 : z = ({s}, ∅)
      · subst h1; simp [blockBound, hadj]
      by_cases h2 : z = (∅, {s})
      · subst h2; simp [blockBound, hadj]
      simp [blockBound, h0, h1, h2]
    refine (sum_le_sum fun z _ => hpt z).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, if_true]
    have hcard : (G.neighborFinset v ∩ {s}).card = 1 := by
      rw [inter_singleton_of_mem hadj]; simp
    rw [hcard]
    have hsf := singleFactor_upper D hq hs
    have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hC : 2 * (Real.exp 1 - 1) * max (2 / (D.c * D.F.η)) (1 / D.aMin) ≤ Cmult D :=
      le_max_right _ _
    calc singleFactor D s * (Real.exp 1 - 1) + singleFactor D s * (Real.exp 1 - 1)
        = 2 * (Real.exp 1 - 1) * singleFactor D s := by ring
      _ ≤ 2 * (Real.exp 1 - 1) * (max (2 / (D.c * D.F.η)) (1 / D.aMin) / q) :=
          mul_le_mul_of_nonneg_left hsf (by positivity)
      _ = (2 * (Real.exp 1 - 1) * max (2 / (D.c * D.F.η)) (1 / D.aMin)) / q := by ring
      _ ≤ Cmult D / q := div_le_div_of_nonneg_right hC hq'.le
      _ = Cmult D * ((1 : ℕ) : ℝ) / q := by simp
  · have hcard : (G.neighborFinset v ∩ {s}).card = 0 := by
      rw [inter_singleton_of_notMem hadj]; simp
    rw [hcard]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    refine le_of_eq (sum_eq_zero fun z _ => ?_)
    by_cases h0 : z = (∅, ∅)
    · subst h0; simp [blockBound]
    by_cases h1 : z = ({s}, ∅)
    · subst h1; simp [blockBound, hadj]
    by_cases h2 : z = (∅, {s})
    · subst h2; simp [blockBound, hadj]
    simp [blockBound, h0, h1, h2]

/-- The exponential moment of the users of the pair in a neighbourhood. -/
theorem multiplicity_moment (hS : Scale D) {a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) (v : W) :
    ∑ x, nuPrime D a b f x * Real.exp (pairUsers G a b v x.1) ≤ Real.exp (Cmult D) := by
  have hq : 0 < q := by have := hS.q_large; omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hJ := joint_instance D hS hab ha hb hf
  have hE := hJ.exp_bound (by norm_num : (0:ℝ) ≤ 1) (blockBound_nonneg D)
    (fun _ z => (((z.1 ∪ z.2) ∩ G.neighborFinset v).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  -- `T = Σ_Y T_Y` over the blocks
  have hlab : ∀ x : St G q, (pairUsers G a b v x.1 : ℝ) =
      ∑ k ∈ blocks D, ((((blockLabel D a b k x.1).1 ∪ (blockLabel D a b k x.1).2) ∩
        G.neighborFinset v).card : ℝ) := by
    intro x
    simp_rw [label_inter]
    unfold pairUsers
    rw [← sum_blocks_card D ((G.neighborFinset v).filter fun u => x.1 u = a ∨ x.1 u = b)]
    push_cast; rfl
  have hblock : ∀ k ∈ blocks D, ∑ z : Finset W × Finset W, blockBound D k z *
      (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤
      Cmult D * (G.neighborFinset v ∩ blockSet D k).card / q := by
    intro k hk
    rcases k with i | s
    · refine (island_exp D hS i v).trans ?_
      apply div_le_div_of_nonneg_right _ hq'.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    · have hs : s ∈ D.F.S := by simpa [blocks] using hk
      exact single_block D hq hs v
  have hsum : ∑ k ∈ blocks D, ∑ z : Finset W × Finset W, blockBound D k z *
      (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1) ≤ Cmult D := by
    refine (sum_le_sum hblock).trans ?_
    rw [← sum_div, ← mul_sum]
    have hc : (∑ k ∈ blocks D, ((G.neighborFinset v ∩ blockSet D k).card : ℝ)) ≤ q := by
      have := sum_blocks_card D (G.neighborFinset v)
      have hdeg := D.F.degree v
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      have : ∑ k ∈ blocks D, (G.neighborFinset v ∩ blockSet D k).card ≤ q := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hq']
    exact mul_le_mul_of_nonneg_left hc (Cmult_nonneg D)
  calc ∑ x, nuPrime D a b f x * Real.exp (pairUsers G a b v x.1)
      = ∑ x ∈ (univ : Finset (St G q)), nuPrime D a b f x *
          Real.exp (∑ k ∈ blocks D, ((((blockLabel D a b k x.1).1 ∪
            (blockLabel D a b k x.1).2) ∩ G.neighborFinset v).card : ℝ)) :=
        sum_congr rfl fun x _ => by rw [hlab x]
    _ ≤ 1 * Real.exp (∑ k ∈ blocks D, ∑ z : Finset W × Finset W, blockBound D k z *
          (Real.exp (((z.1 ∪ z.2) ∩ G.neighborFinset v).card) - 1)) := hE
    _ ≤ Real.exp (Cmult D) := by rw [one_mul]; exact Real.exp_le_exp.mpr hsum

/-- The multiplicity tail under `ν'_p`. -/
theorem multiplicity_tail (hS : Scale D) {a b : ℕ} (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) (v : W) (t : ℝ) :
    ∑ x with t < (pairUsers G a b v x.1 : ℝ), nuPrime D a b f x ≤ Real.exp (Cmult D - t) := by
  have h0 := (nuPrime_sub D (a := a) (b := b) hf).1
  have hM := multiplicity_moment D hS hab ha hb hf v
  calc ∑ x with t < (pairUsers G a b v x.1 : ℝ), nuPrime D a b f x
      ≤ ∑ x with t < (pairUsers G a b v x.1 : ℝ),
          nuPrime D a b f x * Real.exp (pairUsers G a b v x.1 - t) :=
        sum_le_sum fun x hx => le_mul_of_one_le_right (h0 x)
          (Real.one_le_exp (by linarith [(mem_filter.mp hx).2]))
    _ ≤ ∑ x, nuPrime D a b f x * Real.exp (pairUsers G a b v x.1 - t) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun x _ _ => mul_nonneg (h0 x) (Real.exp_pos _).le)
    _ = (∑ x, nuPrime D a b f x * Real.exp (pairUsers G a b v x.1)) * Real.exp (-t) := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (Cmult D) * Real.exp (-t) := mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
    _ = Real.exp (Cmult D - t) := by rw [← Real.exp_add]; ring_nf

private theorem sum_union_le' {α : Type*} [DecidableEq α] (A B : Finset α) (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hg x)

private theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le' _ _ g hg).trans (add_le_add le_rfl ih)

/-- `eq:badmass` with explicit error terms. -/
theorem badmass (hS : Scale D) {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1)
    (Sb : Finset W) (hSb : Sb ⊆ D.F.S) {a' b' : ℝ} (ha' : 10 * a' ≤ D.aMin) :
    ∑ x ∈ badSet G q Sb a' b', nu G q f x ≤
      ∑ s ∈ Sb, failMass G q f (roundFloor D) s +
        q * (Sb.card * Real.exp (Cmult D - b' * q / 10) + errBound D f) := by
  have hq : 1000 ≤ q := hS.q_large
  have hqpos : 0 < q := by omega
  have hnu := nu_nonneg (G := G) (q := q) f
  set t : ℝ := b' * q / 10 with ht
  -- the low-palette events `A_s < a_s q` on `Sb`
  set A : Finset (St G q) := Sb.biUnion fun s =>
    (univ : Finset (St G q)).filter fun x => (palette G q x.1 s : ℝ) < roundFloor D s with hA
  -- the multiplicity events for the pair `(c, c+1 mod q)`
  set E : ℕ → Finset (St G q) := fun c => Sb.biUnion fun i =>
    (univ : Finset (St G q)).filter fun x => t < (pairUsers G c ((c + 1) % q) i x.1 : ℝ) with hE
  have hsub : badSet G q Sb a' b' ⊆ A ∪ (range q).biUnion E := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := (mem_filter.mp hx).2
    rcases hx' with hp | hm
    · refine mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
      refine lt_of_lt_of_le hp ?_
      unfold roundFloor
      exact mul_le_mul_of_nonneg_right (ha'.trans (D.aMin_le_floor i)) (Nat.cast_nonneg _)
    · refine mem_union_right _ ?_
      have hne : (range q).Nonempty := nonempty_range_iff.mpr (by omega)
      obtain ⟨c, hc, hceq⟩ := exists_mem_eq_sup _ hne
        (fun c => ((G.neighborFinset i).filter fun u => x.1 u = c).card)
      refine mem_biUnion.mpr ⟨c, hc, mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      refine lt_of_lt_of_le hm ?_
      unfold maxMult pairUsers
      rw [hceq]
      exact_mod_cast card_le_card fun u hu => by
        simp only [mem_filter] at hu ⊢; exact ⟨hu.1, Or.inl hu.2⟩
  have hEc : ∀ c ∈ range q, ∑ x ∈ E c, nu G q f x ≤
      Sb.card * Real.exp (Cmult D - t) + errBound D f := by
    intro c hc
    have hcq : c < q := mem_range.mp hc
    have hab : c ≠ (c + 1) % q := by
      intro h
      rcases Nat.lt_or_ge (c + 1) q with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h; omega
      · have h2 : c + 1 = q := by omega
        rw [h2, Nat.mod_self] at h; omega
    have hb : (c + 1) % q < q := Nat.mod_lt _ hqpos
    have h0 := (nuPrime_sub D (a := c) (b := (c + 1) % q) hf).1
    -- transfer from `ν'_p` to `ν`
    have h1 : ∑ x ∈ E c, nu G q f x ≤
        ∑ x ∈ E c, nuPrime D c ((c + 1) % q) f x + errBound D f := by
      have : ∑ x ∈ E c, (nu G q f x - nuPrime D c ((c + 1) % q) f x) ≤ errBound D f := by
        refine le_trans ?_ (nuPrime_close D (a := c) (b := (c + 1) % q) hf)
        unfold tvNorm
        refine le_trans (sum_le_sum fun x _ => le_abs_self _) ?_
        refine le_trans (le_of_eq (sum_congr rfl fun x _ => abs_sub_comm _ _)) ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => abs_nonneg _
      rw [sum_sub_distrib] at this
      linarith
    -- the tail under `ν'_p`, one neighbourhood at a time
    have h2 : ∑ x ∈ E c, nuPrime D c ((c + 1) % q) f x ≤ Sb.card * Real.exp (Cmult D - t) := by
      refine (sum_biUnion_le' _ _ _ h0).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i _ => multiplicity_tail D hS hab hcq hb hf i t
    linarith
  calc ∑ x ∈ badSet G q Sb a' b', nu G q f x
      ≤ ∑ x ∈ A ∪ (range q).biUnion E, nu G q f x :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnu x
    _ ≤ ∑ x ∈ A, nu G q f x + ∑ x ∈ (range q).biUnion E, nu G q f x :=
        sum_union_le' _ _ _ hnu
    _ ≤ ∑ s ∈ Sb, failMass G q f (roundFloor D) s +
          ∑ c ∈ range q, (Sb.card * Real.exp (Cmult D - t) + errBound D f) := by
        refine add_le_add ((sum_biUnion_le' _ _ _ hnu).trans (le_of_eq ?_))
          ((sum_biUnion_le' _ _ _ hnu).trans (sum_le_sum hEc))
        rfl
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end

end Endpoint.External.JointSupport
