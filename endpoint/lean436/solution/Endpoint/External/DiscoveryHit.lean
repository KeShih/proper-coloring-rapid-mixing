import Endpoint.External.DiscoveryConstants

/-! # Weights of discovered blocks and the specified-hit bounds (Steps 1–2 of `explore:tail`)

For a block `β` and a labelled support `z` of `β` (pairs of subsets of
`bset β`):

* `wtB β z` is the product bound of `eq:support` for this block record:
  `D_0 w_{Y_i}(z ∩ Y_i) ∏_{satellite users s} C/(γ_s q)` for a superblock,
  `C/(γ_s q)` (on `O`) or `C_H/q` (on `J_exc`) for a user singleton;
  absence at singletons is ignored. `wtD` multiplies exceptional singletons
  by `δ`.
* `r_v` (`rr`) is `M_Y` on island rows, `M_T/γ_v` on satellites, `M_O` on `O`
  and `1` on `J_exc`; `L_v = Σ_{z ∈ N(v) ∩ (𝒞 \ β(v))} r_z / q` (`Lc`).
* `allow β z = exp(Σ_{v ∈ z} L_v) · (e for a superblock)` pays for all future
  stages of the block: the direct stage, and the large-incidence stage of a
  superblock (bins pay with their own factor `e^{-s_{iℓ}}`).
* `price β z = wtD β z · e^{u |z|} · allow β z` is the weight of a child
  together with all its future allowances.

The induction of Step 1 becomes the one-level bound `hit_block`: the prices
of the supports of `β` containing a specified position `v` sum to at most
`r_v / q`; and `root_block`: the unrestricted root sum is at most
`max(e² (D_0 B_u + 1), R)`.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q) (K : Constants)

/-- `r_v`. -/
noncomputable def rr (v : W) : ℝ :=
  if ∃ i, v ∈ E.F.Y i then K.MY
  else if v ∈ E.Jexc then 1
  else if v ∈ E.low then (if E.F.gamma v ≤ E.γstar then K.MT / E.F.gamma v else K.MO)
  else 0

/-- `L_v = Σ_{z ∈ N(v) ∩ (𝒞 \ β(v))} r_z / q`. -/
noncomputable def Lc (v : W) : ℝ :=
  ∑ z ∈ (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v), E.rr K z / q

/-- The singleton factor of `eq:support`. -/
noncomputable def cs (s : W) : ℝ :=
  if s ∈ E.low then K.Clow / (E.F.gamma s * q) else K.CH / q

/-- The product bound of `eq:support` for one block record. -/
noncomputable def wtB : Fin E.F.N ⊕ W → Finset W × Finset W → ℝ
  | Sum.inl i, z =>
    if z.1 ⊆ E.sb i ∧ z.2 ⊆ E.sb i ∧ Disjoint z.1 z.2 then
      K.D0 * islandWeight G q K.Crel (E.F.Y i) (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) *
        ∏ s ∈ rows z \ E.F.Y i, E.cs K s
    else 0
  | Sum.inr s, z => if z = ({s}, ∅) ∨ z = (∅, {s}) then E.cs K s else 0

/-- The record weight with the factor `δ` on exceptional singletons. -/
noncomputable def wtD : Fin E.F.N ⊕ W → Finset W × Finset W → ℝ
  | Sum.inl i, z => E.wtB K (Sum.inl i) z
  | Sum.inr s, z => (if s ∈ E.Jexc then K.δ E.F.η else 1) * E.wtB K (Sum.inr s) z

/-- The allowance of all future stages of a block with support `z`. -/
noncomputable def allow : Fin E.F.N ⊕ W → Finset W × Finset W → ℝ
  | Sum.inl _, z => Real.exp (∑ v ∈ rows z, E.Lc K v) * Real.exp 1
  | Sum.inr _, z => Real.exp (∑ v ∈ rows z, E.Lc K v)

/-- The price of a child: its weight, its tilt `e^{u k}` and its allowances. -/
noncomputable def price (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) : ℝ :=
  E.wtD K β z * Real.exp (K.u * (rows z).card) * E.allow K β z

variable {E K}

private lemma q_pos_of (E : Explorer G q) (v : W) : (0 : ℝ) < q := by
  have := E.F.degree v
  exact_mod_cast (show 0 < q by omega)

private lemma low_S {s : W} (hs : s ∈ E.low) : s ∈ E.F.S := by
  unfold low Setting.low at hs
  exact (mem_filter.mp hs).1

private lemma low_deg {s : W} (hs : s ∈ E.low) : (degIn G E.F.S s : ℝ) < E.ζ * q := by
  unfold low Setting.low at hs
  exact (mem_filter.mp hs).2

private lemma notY_of_S {s : W} (hs : s ∈ E.F.S) : ¬ ∃ i, s ∈ E.F.Y i :=
  fun ⟨i, hi⟩ => disjoint_left.mp (E.F.singles i) hi hs

private lemma sat_mem {s : W} {i : Fin E.F.N} (hs : s ∈ E.sat i) :
    s ∈ E.low ∧ E.F.gamma s ≤ E.γstar ∧ degIn G (E.F.Y i) s = E.maxDeg s := by
  unfold sat at hs
  exact mem_filter.mp hs

private lemma O_mem {s : W} (hs : s ∈ E.O) : s ∈ E.low ∧ E.γstar < E.F.gamma s := by
  unfold O at hs
  exact mem_filter.mp hs

private lemma Jexc_mem {s : W} (hs : s ∈ E.Jexc) : s ∈ E.F.S ∧ s ∉ E.low := by
  have := E.Jsub hs
  rw [mem_sdiff] at this
  exact this

private lemma rr_Y {v : W} {i : Fin E.F.N} (hv : v ∈ E.F.Y i) : E.rr K v = K.MY := by
  unfold rr
  rw [if_pos ⟨i, hv⟩]

private lemma rr_notS {v : W} (hv : v ∉ E.F.S) : E.rr K v = K.MY := by
  rcases E.F.cover v with h | ⟨i, hi⟩
  · exact absurd h hv
  · exact rr_Y hi

private lemma rr_S {s : W} (hs : s ∈ E.F.S) : E.rr K s =
    if s ∈ E.Jexc then 1 else if s ∈ E.low then
      (if E.F.gamma s ≤ E.γstar then K.MT / E.F.gamma s else K.MO) else 0 := by
  unfold rr
  rw [if_neg (notY_of_S hs)]

private lemma rr_S_le (hK : Choice E K) {s : W} (hs : s ∈ E.F.S) :
    0 ≤ E.rr K s ∧ E.rr K s ≤ K.MO + K.MT / (E.F.η / 2) + 1 := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hg := E.gamma_gt hs
  have h2 : 0 ≤ K.MT / (E.F.η / 2) := by positivity
  have h3 : K.MT / E.F.gamma s ≤ K.MT / (E.F.η / 2) :=
    div_le_div_of_nonneg_left hMT.le (by positivity) hg.le
  have h4 : 0 ≤ K.MT / E.F.gamma s := div_nonneg hMT.le (by linarith)
  rw [rr_S hs]
  split_ifs <;> constructor <;> linarith

theorem rr_mem (hK : Choice E K) (v : W) : 0 ≤ E.rr K v ∧ E.rr K v ≤ K.R E.F.η := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hRdef : K.R E.F.η = max (max K.MY (K.MT / (E.F.η / 2))) (max K.MO 1) := rfl
  have hR1 : K.MY ≤ K.R E.F.η := by rw [hRdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hR2 : K.MT / (E.F.η / 2) ≤ K.R E.F.η := by
    rw [hRdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hR3 : K.MO ≤ K.R E.F.η := by rw [hRdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hR4 : (1 : ℝ) ≤ K.R E.F.η := by
    rw [hRdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hS : v ∈ E.F.S
  · have hg := E.gamma_gt hS
    have h3 : K.MT / E.F.gamma v ≤ K.MT / (E.F.η / 2) :=
      div_le_div_of_nonneg_left hMT.le (by positivity) hg.le
    have h4 : 0 ≤ K.MT / E.F.gamma v := div_nonneg hMT.le (by linarith)
    rw [rr_S hS]
    split_ifs <;> constructor <;> linarith
  · rw [rr_notS hS]
    constructor <;> linarith

private lemma rr_le_c (hK : Choice E K) (z : W) :
    E.rr K z ≤ K.MY + (K.MO + K.MT / (E.F.η / 2) + 1) := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have : 0 ≤ K.MT / (E.F.η / 2) := by positivity
  by_cases hS : z ∈ E.F.S
  · have := rr_S_le hK hS
    linarith
  · rw [rr_notS hS]
    linarith

private lemma Lc_le (hK : Choice E K) {v : W} {T : Finset W} {c : ℝ}
    (hsub : (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v) ⊆ T) (hc : ∀ z, E.rr K z ≤ c) :
    E.Lc K v ≤ T.card * c / q := by
  have hc0 : 0 ≤ c := le_trans (rr_mem hK v).1 (hc v)
  unfold Lc
  calc ∑ z ∈ (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v), E.rr K z / q
      ≤ ∑ z ∈ (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v), c / q :=
        sum_le_sum fun z _ => div_le_div_of_nonneg_right (hc z) (Nat.cast_nonneg q)
    _ = ((G.neighborFinset v ∩ E.core) \ E.bset (E.blk v)).card * c / q := by
        rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ T.card * c / q := by
        gcongr

theorem Lc_mem (hK : Choice E K) (v : W) : 0 ≤ E.Lc K v ∧ E.Lc K v ≤ K.R E.F.η := by
  have hq := q_pos_of E v
  have hR := hK.R_ge_one
  constructor
  · exact sum_nonneg fun z _ => div_nonneg (rr_mem hK z).1 hq.le
  · have h := Lc_le hK (T := G.neighborFinset v) (sdiff_subset.trans inter_subset_left)
      (fun z => (rr_mem hK z).2)
    have hd : ((G.neighborFinset v).card : ℝ) ≤ q := by
      rw [G.card_neighborFinset_eq_degree]
      have := E.F.degree v
      exact_mod_cast (by omega : G.degree v ≤ q)
    calc E.Lc K v ≤ _ := h
      _ ≤ q * K.R E.F.η / q := by gcongr
      _ = K.R E.F.η := by field_simp

private lemma blk_sb {i : Fin E.F.N} {v : W} (hv : v ∈ E.sb i) : E.blk v = Sum.inl i :=
  E.blk_eq (by simp [coreBlocks]) hv

private lemma Lc_sub_ext {i : Fin E.F.N} {v : W} (hv : v ∈ E.F.Y i) :
    (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v) ⊆ G.neighborFinset v ∩ (E.F.Y i)ᶜ := by
  rw [blk_sb (mem_union_left _ hv)]
  intro z hz
  simp only [bset, sb, mem_sdiff, mem_inter, mem_union, mem_compl] at hz ⊢
  tauto

/-- `L_v ≤ η (M_Y + M_O + 1) + 2 M_T ≤ A` on island rows. -/
theorem Lc_island (hK : Choice E K) {i : Fin E.F.N} {v : W} (hv : v ∈ E.F.Y i) :
    E.Lc K v ≤ K.Acon := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hq := q_pos_of E v
  have h := Lc_le hK (Lc_sub_ext hv) (rr_le_c hK)
  have hcard : (((G.neighborFinset v ∩ (E.F.Y i)ᶜ).card : ℝ)) ≤ E.F.η * q :=
    E.F.exterior i v hv
  have hc0 : 0 ≤ K.MY + (K.MO + K.MT / (E.F.η / 2) + 1) := by positivity
  have hηc : E.F.η * (K.MT / (E.F.η / 2)) = 2 * K.MT := by field_simp
  have hexp : E.F.η * (K.MY + (K.MO + K.MT / (E.F.η / 2) + 1)) =
      E.F.η * (K.MY + K.MO + 1) + E.F.η * (K.MT / (E.F.η / 2)) := by ring
  have hηb := hK.η
  calc E.Lc K v ≤ _ := h
    _ ≤ E.F.η * q * (K.MY + (K.MO + K.MT / (E.F.η / 2) + 1)) / q := by gcongr
    _ = E.F.η * (K.MY + (K.MO + K.MT / (E.F.η / 2) + 1)) := by
        rw [mul_right_comm, mul_div_cancel_right₀ _ hq.ne']
    _ ≤ K.Acon := by
        unfold Constants.Acon
        linarith

private lemma Lc_split (hK : Choice E K) (v : W) {T : Finset W}
    (hT : (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v) ⊆ T) :
    E.Lc K v ≤ (K.MY * (T.card : ℝ) +
      (K.MO + K.MT / (E.F.η / 2) + 1) * (degIn G E.F.S v : ℝ)) / q := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hq := q_pos_of E v
  have hc : 0 ≤ K.MO + K.MT / (E.F.η / 2) + 1 := by positivity
  unfold Lc
  set I := (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v) with hI
  rw [← sum_filter_add_sum_filter_not I (· ∈ E.F.S), add_div]
  have h1 : ∑ z ∈ I.filter (· ∈ E.F.S), E.rr K z / q ≤
      (K.MO + K.MT / (E.F.η / 2) + 1) * (degIn G E.F.S v : ℝ) / q := by
    calc _ ≤ ∑ z ∈ I.filter (· ∈ E.F.S), (K.MO + K.MT / (E.F.η / 2) + 1) / q :=
          sum_le_sum fun z hz => div_le_div_of_nonneg_right
            (rr_S_le hK (mem_filter.mp hz).2).2 hq.le
      _ = (I.filter (· ∈ E.F.S)).card * (K.MO + K.MT / (E.F.η / 2) + 1) / q := by
          rw [sum_const, nsmul_eq_mul, mul_div_assoc]
      _ ≤ _ := by
          rw [mul_comm ((I.filter _).card : ℝ)]
          gcongr
          unfold degIn
          exact_mod_cast card_le_card (fun z hz => by
            simp only [mem_filter, hI, mem_sdiff, mem_inter] at hz
            exact mem_inter.mpr ⟨hz.1.1.1, hz.2⟩)
  have h2 : ∑ z ∈ I.filter (· ∉ E.F.S), E.rr K z / q ≤ K.MY * (T.card : ℝ) / q := by
    rw [sum_congr rfl fun z hz => by rw [rr_notS (mem_filter.mp hz).2], sum_const, nsmul_eq_mul]
    rw [mul_div_assoc', mul_comm]
    gcongr
    exact (filter_subset _ _).trans hT
  linarith

/-- `L_v ≤ γ_* M_Y + ζ (M_O + M_T/ε + 1) ≤ 1` on satellites. -/
theorem Lc_sat (hK : Choice E K) {i : Fin E.F.N} {v : W} (hv : v ∈ E.sat i) :
    E.Lc K v ≤ 1 := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hq := q_pos_of E v
  obtain ⟨hl, hγ, hdeg⟩ := sat_mem hv
  have hsub : (G.neighborFinset v ∩ E.core) \ E.bset (E.blk v) ⊆
      G.neighborFinset v \ E.F.Y i := by
    rw [blk_sb (mem_union_right _ hv)]
    intro z hz
    simp only [bset, sb, mem_sdiff, mem_inter, mem_union] at hz ⊢
    tauto
  have hsp := Lc_split hK v hsub
  have hc1 : ((G.neighborFinset v \ E.F.Y i).card : ℝ) ≤ E.γstar * q := by
    have h1 := card_sdiff_add_card_inter (G.neighborFinset v) (E.F.Y i)
    have h2 := E.F.degree v
    rw [G.card_neighborFinset_eq_degree] at h1
    have h3 : (G.neighborFinset v ∩ E.F.Y i).card = E.maxDeg v := hdeg
    have hg : E.F.gamma v = 1 - (E.maxDeg v : ℝ) / q := rfl
    have h4 : (q : ℝ) - E.maxDeg v ≤ E.γstar * q := by
      rw [hg] at hγ
      have := mul_le_mul_of_nonneg_right hγ hq.le
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne'] at this
    have h5 : ((G.neighborFinset v \ E.F.Y i).card : ℝ) + E.maxDeg v ≤ q := by
      rw [← h3]
      exact_mod_cast (by omega : (G.neighborFinset v \ E.F.Y i).card +
        (G.neighborFinset v ∩ E.F.Y i).card ≤ q)
    linarith
  have hc2 := low_deg hl
  have hζ := hK.ζ
  have hγY := hK.γY
  rw [le_div_iff₀ (by positivity)] at hγY
  have hMYγ : K.MY * E.γstar ≤ 1 / 2 := by nlinarith
  have hR' : 0 ≤ K.MO + K.MT / (E.F.η / 2) + 1 := by positivity
  refine hsp.trans ?_
  rw [div_le_one hq]
  calc K.MY * ((G.neighborFinset v \ E.F.Y i).card : ℝ) +
        (K.MO + K.MT / (E.F.η / 2) + 1) * (degIn G E.F.S v : ℝ)
      ≤ K.MY * (E.γstar * q) + (K.MO + K.MT / (E.F.η / 2) + 1) * (E.ζ * q) := by
        gcongr
    _ = (K.MY * E.γstar) * q + (E.ζ * (K.MO + K.MT / (E.F.η / 2) + 1)) * q := by ring
    _ ≤ 1 / 2 * q + 1 / 2 * q := by gcongr
    _ = q := by ring

/-- `L_v ≤ M_Y + ζ (M_O + M_T/ε + 1) ≤ M_Y + 1` on `O`. -/
theorem Lc_O (hK : Choice E K) {v : W} (hv : v ∈ E.O) : E.Lc K v ≤ K.MY + 1 := by
  obtain ⟨hMT, hMY, hMO⟩ := hK.M_pos
  have hη := E.F.ηpos
  have hq := q_pos_of E v
  obtain ⟨hl, -⟩ := O_mem hv
  have hsp := Lc_split hK v (T := G.neighborFinset v) (sdiff_subset.trans inter_subset_left)
  have hc1 : ((G.neighborFinset v).card : ℝ) ≤ q := by
    rw [G.card_neighborFinset_eq_degree]
    have := E.F.degree v
    exact_mod_cast (by omega : G.degree v ≤ q)
  have hc2 := low_deg hl
  have hζ := hK.ζ
  have hR' : 0 ≤ K.MO + K.MT / (E.F.η / 2) + 1 := by positivity
  refine hsp.trans ?_
  rw [div_le_iff₀ hq]
  calc K.MY * ((G.neighborFinset v).card : ℝ) +
        (K.MO + K.MT / (E.F.η / 2) + 1) * (degIn G E.F.S v : ℝ)
      ≤ K.MY * q + (K.MO + K.MT / (E.F.η / 2) + 1) * (E.ζ * q) := by
        gcongr
    _ = K.MY * q + (E.ζ * (K.MO + K.MT / (E.F.η / 2) + 1)) * q := by ring
    _ ≤ K.MY * q + 1 / 2 * q := by gcongr
    _ ≤ (K.MY + 1) * q := by nlinarith

/-- The boundary bound: `Σ_{v ∈ Y} L_v ≤ λ_∂ R q`. -/
theorem Lc_island_sum (hK : Choice E K) (i : Fin E.F.N) :
    ∑ v ∈ E.F.Y i, E.Lc K v ≤ E.lam * K.R E.F.η * q := by
  have hR := hK.R_ge_one
  have hlam : 0 ≤ E.lam := by
    unfold lam
    have := E.F.ηpos
    have := E.F.χpos
    positivity
  rcases (E.F.Y i).eq_empty_or_nonempty with he | ⟨v0, -⟩
  · rw [he, sum_empty]
    positivity
  have hq := q_pos_of E v0
  calc ∑ v ∈ E.F.Y i, E.Lc K v
      ≤ ∑ v ∈ E.F.Y i, (degIn G (E.F.Y i)ᶜ v : ℝ) * K.R E.F.η / q :=
        sum_le_sum fun v hv => Lc_le hK (Lc_sub_ext hv) (fun z => (rr_mem hK z).2)
    _ = (edgesTo G (E.F.Y i) (E.F.Y i)ᶜ : ℝ) * K.R E.F.η / q := by
        unfold edgesTo
        push_cast
        rw [sum_mul, sum_div]
    _ ≤ (E.lam * q ^ 2) * K.R E.F.η / q := by
        gcongr
        exact E.boundary_lam i
    _ = E.lam * K.R E.F.η * q := by field_simp

private lemma rows_inter_of {C : ℝ} {Y : Finset W} {z : Finset W × Finset W}
    (h : islandWeight G q C Y z ≠ 0) : rows z ∩ Y = rows z := by
  obtain ⟨h1, h2, -⟩ := islandWeight_support h
  exact inter_eq_left.mpr (union_subset h1 h2)

private lemma weight_inter (C : ℝ) (Y : Finset W) (f : Finset W → ℝ) (z : Finset W × Finset W) :
    islandWeight G q C Y z * f (rows z ∩ Y) = islandWeight G q C Y z * f (rows z) := by
  by_cases h : islandWeight G q C Y z = 0
  · rw [h, zero_mul, zero_mul]
  · rw [rows_inter_of h]

private lemma hit_inter (C : ℝ) (Y : Finset W) (a : ℝ) {v : W} (hv : v ∈ Y) :
    Endpoint.Explore.hit (islandWeight G q C Y) (fun z => rows z ∩ Y) a v =
      Endpoint.Explore.hit (islandWeight G q C Y) rows a v := by
  unfold Endpoint.Explore.hit
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  have hiff : (v ∈ rows z ∩ Y) ↔ v ∈ rows z := by simp [hv]
  simp only [hiff]
  split_ifs
  · exact weight_inter C Y (fun s => Real.exp (a * s.card)) z
  · rfl

private lemma Y_card (i : Fin E.F.N) : (E.F.Y i).card ≤ 2 * q := by
  have h1 := E.F.size_hi i
  have h2 := E.F.ηsmall
  have h3 := E.F.ηpos
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h4 : ((E.F.Y i).card : ℝ) ≤ 2 * q := by nlinarith
  exact_mod_cast h4

/-- The island sum without a specified hit, with user weights and direct contacts:
`D_0 Σ_Z w_Y(Z) exp(u|Z| + Σ_{v ∈ Z} L_v) ≤ D_0 B_u + 1`. -/
theorem island_free (hK : Choice E K) (i : Fin E.F.N) :
    ∑ z : Finset W × Finset W, K.D0 * islandWeight G q K.Crel (E.F.Y i) z *
      Real.exp (K.u * (rows z).card + ∑ v ∈ rows z, E.Lc K v) ≤
        K.D0 * momentB K.Crel K.u + 1 := by
  have hD0 := hK.D0pos
  have hB1 := momentB_pos hK.Crel K.u
  rcases isEmpty_or_nonempty W with hW | ⟨⟨v0⟩⟩
  · have hz : ∀ z : Finset W × Finset W, z = (∅, ∅) := fun z =>
      Prod.ext (Finset.eq_empty_of_isEmpty _) (Finset.eq_empty_of_isEmpty _)
    rw [Fintype.sum_eq_single (∅, ∅) (fun z hz' => absurd (hz z) hz')]
    simp [islandWeight, classW, rows]
    nlinarith
  have hq := q_pos_of E v0
  have hqn : 0 < q := by exact_mod_cast hq
  have hY := Y_card (E := E) i
  have hw : ∀ z, 0 ≤ islandWeight G q K.Crel (E.F.Y i) z := islandWeight_nonneg hK.Crel _
  have e1 : ∀ z, islandWeight G q K.Crel (E.F.Y i) z * Real.exp (K.u * (rows z ∩ E.F.Y i).card) =
      islandWeight G q K.Crel (E.F.Y i) z * Real.exp (K.u * (rows z).card) := fun z =>
    weight_inter K.Crel (E.F.Y i) (fun s => Real.exp (K.u * s.card)) z
  have e2 : ∀ z, islandWeight G q K.Crel (E.F.Y i) z *
      Real.exp (K.u * (rows z ∩ E.F.Y i).card + ∑ v ∈ rows z ∩ E.F.Y i, E.Lc K v) =
      islandWeight G q K.Crel (E.F.Y i) z *
        Real.exp (K.u * (rows z).card + ∑ v ∈ rows z, E.Lc K v) := fun z =>
    weight_inter K.Crel (E.F.Y i) (fun s => Real.exp (K.u * s.card + ∑ v ∈ s, E.Lc K v)) z
  have hm : ∑ z, islandWeight G q K.Crel (E.F.Y i) z *
      Real.exp (K.u * (rows z ∩ E.F.Y i).card) ≤ momentB K.Crel K.u := by
    rw [sum_congr rfl fun z _ => e1 z]
    exact moment_total hqn hK.Crel hY K.u
  have hh : ∀ v ∈ E.F.Y i, Endpoint.Explore.hit (islandWeight G q K.Crel (E.F.Y i))
      (fun z => rows z ∩ E.F.Y i) (K.u + K.Acon) v ≤ momentB K.Crel (K.u + K.Acon) / q := by
    intro v hv
    rw [hit_inter K.Crel (E.F.Y i) _ hv]
    exact moment_hit hqn hK.Crel hY _ v
  have key := Endpoint.Explore.island_unforced (E.F.Y i) (islandWeight G q K.Crel (E.F.Y i))
    (fun z => rows z ∩ E.F.Y i) (E.Lc K) K.u K.Acon (momentB K.Crel K.u)
    (momentB K.Crel (K.u + K.Acon) / q) hw (fun z => inter_subset_right)
    (fun v _ => (Lc_mem hK v).1) (fun v hv => Lc_island hK hv) hm hh
  rw [sum_congr rfl fun z _ => e2 z] at key
  have hsum := Lc_island_sum hK i
  have hB2 := momentB_pos hK.Crel (K.u + K.Acon)
  have hlamY := hK.lamY
  have hB2q : 0 ≤ momentB K.Crel (K.u + K.Acon) / q := by positivity
  calc ∑ z : Finset W × Finset W, K.D0 * islandWeight G q K.Crel (E.F.Y i) z *
        Real.exp (K.u * (rows z).card + ∑ v ∈ rows z, E.Lc K v)
      = K.D0 * ∑ z : Finset W × Finset W, islandWeight G q K.Crel (E.F.Y i) z *
        Real.exp (K.u * (rows z).card + ∑ v ∈ rows z, E.Lc K v) := by
        rw [mul_sum]
        simp only [mul_assoc]
    _ ≤ K.D0 * (momentB K.Crel K.u + momentB K.Crel (K.u + K.Acon) / q *
        ∑ v ∈ E.F.Y i, E.Lc K v) := by gcongr
    _ ≤ K.D0 * (momentB K.Crel K.u + momentB K.Crel (K.u + K.Acon) / q *
        (E.lam * K.R E.F.η * q)) := by gcongr
    _ = K.D0 * momentB K.Crel K.u +
        K.D0 * momentB K.Crel (K.u + K.Acon) * E.lam * K.R E.F.η := by
        field_simp
    _ ≤ K.D0 * momentB K.Crel K.u + 1 := by linarith

/-- `cc s = cs s e^u e^{L_s}`. -/
private noncomputable def cc (E : Explorer G q) (K : Constants) (s : W) : ℝ :=
  E.cs K s * Real.exp K.u * Real.exp (E.Lc K s)

private lemma cs_low {s : W} (hs : s ∈ E.low) : E.cs K s = K.Clow / (E.F.gamma s * q) := by
  unfold cs
  rw [if_pos hs]

private lemma cs_nonneg (hK : Choice E K) (s : W) : 0 ≤ E.cs K s := by
  unfold cs
  split_ifs with h
  · have h1 := E.gamma_gt (low_S h)
    have h2 := E.F.ηpos
    have h3 := hK.Clow
    have : 0 < E.F.gamma s := by linarith
    positivity
  · have := hK.CH
    positivity

private lemma cc_nonneg (hK : Choice E K) (s : W) : 0 ≤ cc E K s := by
  unfold cc
  have := cs_nonneg hK s
  positivity

private lemma cc_le_low (hK : Choice E K) {s : W} (hs : s ∈ E.low) {b : ℝ}
    (hL : E.Lc K s ≤ b) :
    cc E K s ≤ K.Clow * Real.exp (K.u + b) / (E.F.gamma s * q) := by
  have hpos : 0 ≤ K.Clow / (E.F.gamma s * q) := by
    rw [← cs_low hs]
    exact cs_nonneg hK s
  unfold cc
  rw [cs_low hs, Real.exp_add]
  calc K.Clow / (E.F.gamma s * q) * Real.exp K.u * Real.exp (E.Lc K s)
      ≤ K.Clow / (E.F.gamma s * q) * Real.exp K.u * Real.exp b := by gcongr
    _ = _ := by ring

private lemma sat_sum (hK : Choice E K) (i : Fin E.F.N) :
    ∑ s ∈ E.sat i, 2 * cc E K s ≤ 1 := by
  rcases (E.sat i).eq_empty_or_nonempty with he | ⟨s0, -⟩
  · rw [he, sum_empty]
    norm_num
  have hq := q_pos_of E s0
  have hη := E.F.ηpos
  have hC := hK.Clow
  have hlam : 0 ≤ E.lam := by
    unfold lam
    have := E.F.χpos
    positivity
  have hterm : ∀ s ∈ E.sat i, 2 * cc E K s ≤
      2 * (K.Clow * Real.exp (K.u + 1) / (E.F.η / 2 * q)) := by
    intro s hs
    obtain ⟨hl, -, -⟩ := sat_mem hs
    have hg := E.gamma_gt (low_S hl)
    have h1 := cc_le_low hK hl (Lc_sat hK hs)
    have h2 : K.Clow * Real.exp (K.u + 1) / (E.F.gamma s * q) ≤
        K.Clow * Real.exp (K.u + 1) / (E.F.η / 2 * q) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hg.le hq.le
    linarith
  have hcard := E.sat_card i
  calc ∑ s ∈ E.sat i, 2 * cc E K s
      ≤ ∑ s ∈ E.sat i, 2 * (K.Clow * Real.exp (K.u + 1) / (E.F.η / 2 * q)) := sum_le_sum hterm
    _ = (E.sat i).card * (2 * (K.Clow * Real.exp (K.u + 1) / (E.F.η / 2 * q))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * E.lam * q) * (2 * (K.Clow * Real.exp (K.u + 1) / (E.F.η / 2 * q))) := by
        gcongr
    _ = 4 * K.Clow * E.lam * Real.exp (K.u + 1) / (E.F.η / 2) := by
        field_simp
        ring
    _ ≤ 1 := hK.lamT

/-- The satellite choices of one island cost at most `e`. -/
theorem sat_prod (hK : Choice E K) (i : Fin E.F.N) :
    ∏ s ∈ E.sat i, (1 + 2 * E.cs K s * Real.exp K.u * Real.exp (E.Lc K s)) ≤ Real.exp 1 := by
  have hc : ∀ s, 2 * E.cs K s * Real.exp K.u * Real.exp (E.Lc K s) = 2 * cc E K s := by
    intro s
    unfold cc
    ring
  simp only [hc]
  calc ∏ s ∈ E.sat i, (1 + 2 * cc E K s)
      ≤ ∏ s ∈ E.sat i, Real.exp (2 * cc E K s) := by
        refine prod_le_prod₀ (fun s _ => ?_) (fun s _ => ?_)
        · have := cc_nonneg hK s
          linarith
        · have := Real.add_one_le_exp (2 * cc E K s)
          linarith
    _ = Real.exp (∑ s ∈ E.sat i, 2 * cc E K s) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (sat_sum hK i)

/-- The satellite factor of one class of a superblock support. -/
private noncomputable def kk (E : Explorer G q) (K : Constants) (i : Fin E.F.N)
    (A : Finset W) : ℝ :=
  if A ⊆ E.sat i then ∏ s ∈ A, cc E K s else 0

/-- The island factor of a superblock support. -/
private noncomputable def gg (E : Explorer G q) (K : Constants) (i : Fin E.F.N)
    (a : Finset W × Finset W) : ℝ :=
  K.D0 * islandWeight G q K.Crel (E.F.Y i) a *
    Real.exp (K.u * (rows a).card + ∑ v ∈ rows a, E.Lc K v)

private lemma kk_nonneg (hK : Choice E K) (i : Fin E.F.N) (A : Finset W) : 0 ≤ kk E K i A := by
  unfold kk
  split_ifs
  · exact prod_nonneg fun s _ => cc_nonneg hK s
  · exact le_refl _

private lemma gg_nonneg (hK : Choice E K) (i : Fin E.F.N) (a : Finset W × Finset W) :
    0 ≤ gg E K i a := by
  unfold gg
  have := hK.D0pos
  have := islandWeight_nonneg (G := G) (q := q) hK.Crel (E.F.Y i) a
  positivity

private lemma kk_sum (i : Fin E.F.N) :
    ∑ A : Finset W, kk E K i A = ∏ s ∈ E.sat i, (1 + cc E K s) := by
  rw [prod_one_add]
  unfold kk
  rw [← sum_filter]
  congr 1
  ext A
  simp [mem_powerset]

private lemma kk_sq_le (hK : Choice E K) (i : Fin E.F.N) :
    (∑ A : Finset W, kk E K i A) * (∑ A : Finset W, kk E K i A) ≤ Real.exp 1 := by
  rw [kk_sum]
  have h1 : ∏ s ∈ E.sat i, (1 + cc E K s) ≤ Real.exp (∑ s ∈ E.sat i, cc E K s) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun s _ => by have := cc_nonneg hK s; linarith)
      (fun s _ => by have := Real.add_one_le_exp (cc E K s); linarith)
  have h0 : 0 ≤ ∏ s ∈ E.sat i, (1 + cc E K s) :=
    prod_nonneg fun s _ => by have := cc_nonneg hK s; linarith
  have h2 : Real.exp (∑ s ∈ E.sat i, cc E K s) * Real.exp (∑ s ∈ E.sat i, cc E K s) ≤
      Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := sat_sum hK i
    rw [← mul_sum] at this
    linarith
  calc _ ≤ Real.exp (∑ s ∈ E.sat i, cc E K s) * Real.exp (∑ s ∈ E.sat i, cc E K s) :=
        mul_le_mul h1 h1 h0 (Real.exp_pos _).le
    _ ≤ _ := h2

private lemma sum_comp_le {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (π : α → β)
    (hπ : Set.InjOn π s) (F : β → ℝ) (hF : ∀ b, 0 ≤ F b) :
    ∑ x ∈ s, F (π x) ≤ ∑ b, F b := by
  rw [← sum_image hπ]
  exact sum_le_univ_sum_of_nonneg hF

private lemma sum_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ)
    (F : α × β → ℝ) (hF : ∀ x, F x = f x.1 * g x.2) :
    ∑ x, F x = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
  simp only [hF]

private lemma kk_hit (hK : Choice E K) (i : Fin E.F.N) (v : W) :
    ∑ A : Finset W, (if v ∈ A then kk E K i A else 0) ≤
      cc E K v * ∑ A : Finset W, kk E K i A := by
  rw [← sum_filter]
  calc ∑ A ∈ univ.filter (fun A : Finset W => v ∈ A), kk E K i A
      ≤ ∑ A ∈ univ.filter (fun A : Finset W => v ∈ A), cc E K v * kk E K i (A.erase v) := by
        refine sum_le_sum fun A hA => ?_
        have hvA := (mem_filter.mp hA).2
        by_cases hs : A ⊆ E.sat i
        · have e1 : kk E K i A = ∏ s ∈ A, cc E K s := if_pos hs
          have e2 : kk E K i (A.erase v) = ∏ s ∈ A.erase v, cc E K s :=
            if_pos ((erase_subset v A).trans hs)
          rw [e1, e2, mul_prod_erase A (cc E K) hvA]
        · have e1 : kk E K i A = 0 := if_neg hs
          rw [e1]
          exact mul_nonneg (cc_nonneg hK v) (kk_nonneg hK i _)
    _ = cc E K v * ∑ A ∈ univ.filter (fun A : Finset W => v ∈ A), kk E K i (A.erase v) := by
        rw [mul_sum]
    _ ≤ cc E K v * ∑ A : Finset W, kk E K i A := by
        apply mul_le_mul_of_nonneg_left _ (cc_nonneg hK v)
        refine sum_comp_le _ (fun A : Finset W => A.erase v) ?_ (kk E K i) (kk_nonneg hK i)
        intro A hA B hB h
        have hvA : v ∈ A := (mem_filter.mp (mem_coe.mp hA)).2
        have hvB : v ∈ B := (mem_filter.mp (mem_coe.mp hB)).2
        simp only at h
        rw [← insert_erase hvA, ← insert_erase hvB, h]

omit [Fintype W] in
private lemma split_inj (Y : Finset W) :
    Function.Injective (fun z : Finset W × Finset W =>
      ((z.1 ∩ Y, z.2 ∩ Y), (z.1 \ Y, z.2 \ Y))) := by
  intro z z' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine Prod.ext ?_ ?_
  · rw [← sdiff_union_inter z.1 Y, h1, h3, sdiff_union_inter]
  · rw [← sdiff_union_inter z.2 Y, h2, h4, sdiff_union_inter]

/-- The factorisation of a superblock price into island and satellite parts. -/
private lemma price_le (hK : Choice E K) (i : Fin E.F.N) (z : Finset W × Finset W) :
    E.price K (Sum.inl i) z ≤ Real.exp 1 * gg E K i (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) *
      (kk E K i (z.1 \ E.F.Y i) * kk E K i (z.2 \ E.F.Y i)) := by
  have hR : 0 ≤ Real.exp 1 * gg E K i (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) *
      (kk E K i (z.1 \ E.F.Y i) * kk E K i (z.2 \ E.F.Y i)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (gg_nonneg hK i _))
      (mul_nonneg (kk_nonneg hK i _) (kk_nonneg hK i _))
  unfold price
  simp only [wtD, wtB, allow]
  split_ifs with hz
  · obtain ⟨hz1, hz2, hd⟩ := hz
    have hsat : ∀ A : Finset W, A ⊆ E.sb i → A \ E.F.Y i ⊆ E.sat i := by
      intro A hA x hx
      have h1 := hA (mem_sdiff.mp hx).1
      simp only [sb, mem_union] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (mem_sdiff.mp hx).2
      · exact h1
    have e1 : kk E K i (z.1 \ E.F.Y i) = ∏ s ∈ z.1 \ E.F.Y i, cc E K s := if_pos (hsat _ hz1)
    have e2 : kk E K i (z.2 \ E.F.Y i) = ∏ s ∈ z.2 \ E.F.Y i, cc E K s := if_pos (hsat _ hz2)
    have hdisj : Disjoint (z.1 \ E.F.Y i) (z.2 \ E.F.Y i) :=
      Disjoint.mono sdiff_subset sdiff_subset hd
    have hu : z.1 \ E.F.Y i ∪ z.2 \ E.F.Y i = rows z \ E.F.Y i :=
      (union_sdiff_distrib _ _ _).symm
    have hrows : rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) = rows z ∩ E.F.Y i :=
      (union_inter_distrib_right _ _ _).symm
    rw [e1, e2, ← prod_union hdisj, hu]
    unfold gg
    rw [hrows]
    simp only [cc, prod_mul_distrib, prod_const]
    rw [← Real.exp_sum]
    have hc : ((rows z).card : ℝ) = (rows z ∩ E.F.Y i).card + (rows z \ E.F.Y i).card := by
      exact_mod_cast (card_inter_add_card_sdiff _ _).symm
    have hs : ∑ v ∈ rows z, E.Lc K v =
        ∑ v ∈ rows z ∩ E.F.Y i, E.Lc K v + ∑ v ∈ rows z \ E.F.Y i, E.Lc K v :=
      (sum_inter_add_sum_sdiff _ _ _).symm
    have hpow : Real.exp K.u ^ (rows z \ E.F.Y i).card =
        Real.exp (K.u * ((rows z \ E.F.Y i).card : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]
    rw [hc, hs, hpow, mul_add, Real.exp_add, Real.exp_add, Real.exp_add]
    apply le_of_eq
    ring
  · simp only [zero_mul]
    exact hR

/-- Sum of superblock prices over a family of supports, bounded through the factorisation. -/
private lemma sum_price_le (hK : Choice E K) (i : Fin E.F.N) (s : Finset (Finset W × Finset W))
    (F : (Finset W × Finset W) × (Finset W × Finset W) → ℝ) (hF : ∀ y, 0 ≤ F y)
    (hle : ∀ z ∈ s, Real.exp 1 * gg E K i (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) *
      (kk E K i (z.1 \ E.F.Y i) * kk E K i (z.2 \ E.F.Y i)) ≤
        F ((z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i), (z.1 \ E.F.Y i, z.2 \ E.F.Y i))) :
    ∑ z ∈ s, E.price K (Sum.inl i) z ≤ ∑ y, F y := by
  calc ∑ z ∈ s, E.price K (Sum.inl i) z
      ≤ ∑ z ∈ s, F ((fun z : Finset W × Finset W =>
          ((z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i), (z.1 \ E.F.Y i, z.2 \ E.F.Y i))) z) :=
        sum_le_sum fun z hz => (price_le hK i z).trans (hle z hz)
    _ ≤ ∑ y, F y := sum_comp_le s _ ((split_inj _).injOn) F hF

private lemma island_hit (hK : Choice E K) (i : Fin E.F.N) (v : W) :
    ∑ a, (if v ∈ rows a then gg E K i a else 0) ≤
      K.D0 * (momentB K.Crel (K.u + K.Acon) / q) := by
  have hq := q_pos_of E v
  have hqn : 0 < q := by exact_mod_cast hq
  have hY := Y_card (E := E) i
  have hh := moment_hit (G := G) hqn hK.Crel hY (K.u + K.Acon) v
  unfold Endpoint.Explore.hit at hh
  rw [sum_filter] at hh
  calc ∑ a, (if v ∈ rows a then gg E K i a else 0)
      ≤ ∑ a, K.D0 * (if v ∈ rows a then islandWeight G q K.Crel (E.F.Y i) a *
          Real.exp ((K.u + K.Acon) * (rows a).card) else 0) := by
        refine sum_le_sum fun a _ => ?_
        split_ifs with ha
        · unfold gg
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hK.D0pos.le
          by_cases hw : islandWeight G q K.Crel (E.F.Y i) a = 0
          · rw [hw, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (islandWeight_nonneg hK.Crel _ _)
            apply Real.exp_le_exp.mpr
            obtain ⟨h1, h2, -⟩ := islandWeight_support hw
            have hsub : rows a ⊆ E.F.Y i := union_subset h1 h2
            have hL : ∑ x ∈ rows a, E.Lc K x ≤ (rows a).card * K.Acon := by
              have := sum_le_card_nsmul (rows a) (E.Lc K) K.Acon
                (fun x hx => Lc_island hK (hsub hx))
              simpa [nsmul_eq_mul] using this
            have e : (K.u + K.Acon) * ((rows a).card : ℝ) =
                K.u * (rows a).card + (rows a).card * K.Acon := by ring
            linarith
        · simp
    _ = K.D0 * ∑ a, (if v ∈ rows a then islandWeight G q K.Crel (E.F.Y i) a *
          Real.exp ((K.u + K.Acon) * (rows a).card) else 0) := (mul_sum _ _ _).symm
    _ ≤ K.D0 * (momentB K.Crel (K.u + K.Acon) / q) :=
        mul_le_mul_of_nonneg_left hh hK.D0pos.le

/-- The specified-hit bound: the prices of the supports of a core block containing
a given position `v` sum to at most `r_v / q`. -/
theorem hit_block (hK : Choice E K) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks) {v : W}
    (hv : v ∈ E.bset β) :
    ∑ z ∈ univ.filter (fun z : Finset W × Finset W => v ∈ rows z), E.price K β z ≤
      E.rr K v / q := by
  have hq := q_pos_of E v
  rcases β with i | s
  · have hv' : v ∈ E.F.Y i ∪ E.sat i := hv
    have hP := kk_sq_le hK i
    have hP0 : 0 ≤ ∑ A : Finset W, kk E K i A := sum_nonneg fun A _ => kk_nonneg hK i A
    rcases mem_union.mp hv' with hY | hS
    · -- an island hit
      have hle := sum_price_le hK i (univ.filter fun z : Finset W × Finset W => v ∈ rows z)
        (fun y => Real.exp 1 * (if v ∈ rows y.1 then gg E K i y.1 else 0) *
          (kk E K i y.2.1 * kk E K i y.2.2))
        (fun y => mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (by split_ifs; exact gg_nonneg hK i _; exact le_refl _))
          (mul_nonneg (kk_nonneg hK i _) (kk_nonneg hK i _)))
        (fun z hz => by
          have hvz : v ∈ rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) := by
            have := (mem_filter.mp hz).2
            simp only [rows, mem_union, mem_inter] at this ⊢
            tauto
          simp only [if_pos hvz]
          exact le_refl _)
      have hcomp : ∑ y : (Finset W × Finset W) × (Finset W × Finset W),
          Real.exp 1 * (if v ∈ rows y.1 then gg E K i y.1 else 0) *
            (kk E K i y.2.1 * kk E K i y.2.2) =
          (∑ a, Real.exp 1 * (if v ∈ rows a then gg E K i a else 0)) *
            ((∑ A : Finset W, kk E K i A) * (∑ A : Finset W, kk E K i A)) := by
        rw [← sum_prod_mul (kk E K i) (kk E K i)
          (fun b : Finset W × Finset W => kk E K i b.1 * kk E K i b.2) (fun y => rfl)]
        exact sum_prod_mul (fun a => Real.exp 1 * (if v ∈ rows a then gg E K i a else 0))
          (fun b : Finset W × Finset W => kk E K i b.1 * kk E K i b.2) _ (fun y => rfl)
      rw [hcomp, ← mul_sum] at hle
      have hisl := island_hit hK i v
      have hX0 : 0 ≤ ∑ a, (if v ∈ rows a then gg E K i a else 0) :=
        sum_nonneg fun a _ => by split_ifs; exact gg_nonneg hK i _; exact le_refl _
      rw [rr_Y hY]
      have hMY := hK.MY
      have hB := momentB_pos hK.Crel (K.u + K.Acon)
      calc _ ≤ _ := hle
        _ ≤ Real.exp 1 * (K.D0 * (momentB K.Crel (K.u + K.Acon) / q)) * Real.exp 1 := by
            apply mul_le_mul _ hP (mul_nonneg hP0 hP0) (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg hK.D0pos.le (div_nonneg (by linarith) hq.le)))
            exact mul_le_mul_of_nonneg_left hisl (Real.exp_pos _).le
        _ = Real.exp 2 * K.D0 * momentB K.Crel (K.u + K.Acon) / q := by
            rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
            ring
        _ ≤ K.MY / q := div_le_div_of_nonneg_right hMY hq.le
    · -- a satellite hit
      obtain ⟨hl, hγ, -⟩ := sat_mem hS
      have hvS := low_S hl
      have hvY : v ∉ E.F.Y i := fun h => disjoint_left.mp (E.F.singles i) h hvS
      have hle := sum_price_le hK i (univ.filter fun z : Finset W × Finset W => v ∈ rows z)
        (fun y => Real.exp 1 * gg E K i y.1 *
          ((if v ∈ y.2.1 then kk E K i y.2.1 else 0) * kk E K i y.2.2 +
            kk E K i y.2.1 * (if v ∈ y.2.2 then kk E K i y.2.2 else 0)))
        (fun y => mul_nonneg (mul_nonneg (Real.exp_pos _).le (gg_nonneg hK i _))
          (add_nonneg
            (mul_nonneg (by split_ifs; exact kk_nonneg hK i _; exact le_refl _)
              (kk_nonneg hK i _))
            (mul_nonneg (kk_nonneg hK i _)
              (by split_ifs; exact kk_nonneg hK i _; exact le_refl _))))
        (fun z hz => by
          have hvz := (mem_filter.mp hz).2
          simp only [rows, mem_union] at hvz
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (Real.exp_pos _).le (gg_nonneg hK i _))
          have k1 := kk_nonneg hK i (z.1 \ E.F.Y i)
          have k2 := kk_nonneg hK i (z.2 \ E.F.Y i)
          rcases hvz with h1 | h2
          · have : v ∈ z.1 \ E.F.Y i := mem_sdiff.mpr ⟨h1, hvY⟩
            simp only [if_pos this]
            split_ifs
            · nlinarith
            · nlinarith
          · have : v ∈ z.2 \ E.F.Y i := mem_sdiff.mpr ⟨h2, hvY⟩
            simp only [if_pos this]
            split_ifs
            · nlinarith
            · nlinarith)
      set P := ∑ A : Finset W, kk E K i A with hPdef
      set Pv := ∑ A : Finset W, (if v ∈ A then kk E K i A else 0) with hPvdef
      have hcomp : ∑ y : (Finset W × Finset W) × (Finset W × Finset W),
          Real.exp 1 * gg E K i y.1 *
            ((if v ∈ y.2.1 then kk E K i y.2.1 else 0) * kk E K i y.2.2 +
              kk E K i y.2.1 * (if v ∈ y.2.2 then kk E K i y.2.2 else 0)) =
          (∑ a, Real.exp 1 * gg E K i a) * (Pv * P + P * Pv) := by
        have h1 := sum_prod_mul (fun A : Finset W => if v ∈ A then kk E K i A else 0) (kk E K i)
          (fun b : Finset W × Finset W => (if v ∈ b.1 then kk E K i b.1 else 0) * kk E K i b.2)
          (fun y => rfl)
        have h2 := sum_prod_mul (kk E K i) (fun A : Finset W => if v ∈ A then kk E K i A else 0)
          (fun b : Finset W × Finset W => kk E K i b.1 * (if v ∈ b.2 then kk E K i b.2 else 0))
          (fun y => rfl)
        rw [hPvdef, hPdef, ← h1, ← h2, ← sum_add_distrib]
        exact sum_prod_mul (fun a => Real.exp 1 * gg E K i a)
          (fun b : Finset W × Finset W => (if v ∈ b.1 then kk E K i b.1 else 0) * kk E K i b.2 +
            kk E K i b.1 * (if v ∈ b.2 then kk E K i b.2 else 0)) _ (fun y => rfl)
      rw [hcomp, ← mul_sum] at hle
      have hX := island_free hK i
      have hX' : ∑ a, gg E K i a ≤ K.D0 * momentB K.Crel K.u + 1 := hX
      have hX0 : 0 ≤ ∑ a, gg E K i a := sum_nonneg fun a _ => gg_nonneg hK i a
      have hPv := kk_hit hK i v
      have hPv0 : 0 ≤ Pv := sum_nonneg fun A _ => by
        split_ifs
        · exact kk_nonneg hK i _
        · exact le_refl _
      have hcv := cc_le_low hK hl (Lc_sat hK hS)
      have hcv0 := cc_nonneg hK v
      have hg := E.gamma_gt hvS
      have hη := E.F.ηpos
      have hγpos : 0 < E.F.gamma v := by linarith
      have hD := momentB_pos hK.Crel K.u
      have hD0 := hK.D0pos
      have hC := hK.Clow
      have hnJ : v ∉ E.Jexc := fun h => (Jexc_mem h).2 hl
      have hrr : E.rr K v = K.MT / E.F.gamma v := by
        rw [rr_S hvS, if_neg hnJ, if_pos hl, if_pos hγ]
      rw [hrr]
      have hPP : Pv * P ≤ cc E K v * (P * P) := by
        have := mul_le_mul_of_nonneg_right hPv hP0
        linarith [show cc E K v * P * P = cc E K v * (P * P) by ring]
      have hcPP : cc E K v * (P * P) ≤
          K.Clow * Real.exp (K.u + 1) / (E.F.gamma v * q) * Real.exp 1 :=
        mul_le_mul hcv hP (mul_nonneg hP0 hP0)
          (div_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (mul_pos hγpos hq).le)
      calc _ ≤ _ := hle
        _ = 2 * Real.exp 1 * (∑ a, gg E K i a) * (Pv * P) := by ring
        _ ≤ 2 * Real.exp 1 * (K.D0 * momentB K.Crel K.u + 1) *
            (K.Clow * Real.exp (K.u + 1) / (E.F.gamma v * q) * Real.exp 1) := by
            apply mul_le_mul _ (hPP.trans hcPP) (mul_nonneg hPv0 hP0)
              (mul_nonneg (by positivity) (by nlinarith))
            exact mul_le_mul_of_nonneg_left hX' (by positivity)
        _ = 2 * K.Clow * Real.exp (K.u + 1) * Real.exp 2 * (K.D0 * momentB K.Crel K.u + 1) /
            (E.F.gamma v * q) := by
            rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
            ring
        _ ≤ K.MT / (E.F.gamma v * q) :=
            div_le_div_of_nonneg_right hK.MT (mul_pos hγpos hq).le
        _ = K.MT / E.F.gamma v / q := by rw [div_div]
  · -- a singleton block
    have hs : s ∈ E.O ∪ E.Jexc := by simpa [coreBlocks] using hβ
    have hvs : v = s := by simpa [bset] using hv
    subst hvs
    have hsum : ∑ z ∈ univ.filter (fun z : Finset W × Finset W => v ∈ rows z),
        E.price K (Sum.inr v) z =
        2 * ((if v ∈ E.Jexc then K.δ E.F.η else 1) * E.cs K v * Real.exp K.u *
          Real.exp (E.Lc K v)) := by
      rw [sum_filter, Fintype.sum_eq_add ({v}, ∅) (∅, {v}) (by simp) ?_]
      · simp [price, wtD, wtB, allow, rows]
        split_ifs <;> ring
      · intro z hz
        have h1 : ¬ (z = ({v}, ∅) ∨ z = (∅, {v})) := by tauto
        simp [price, wtD, wtB, h1]
    rw [hsum]
    rcases mem_union.mp hs with hO | hJ
    · obtain ⟨hl, hγ⟩ := O_mem hO
      have hnJ : v ∉ E.Jexc := fun h => (Jexc_mem h).2 hl
      have hrr : E.rr K v = K.MO := by
        rw [rr_S (low_S hl), if_neg hnJ, if_pos hl, if_neg (not_le.mpr hγ)]
      rw [hrr, if_neg hnJ, one_mul]
      have hc := cc_le_low hK hl (Lc_O hK hO)
      have hcc : E.cs K v * Real.exp K.u * Real.exp (E.Lc K v) = cc E K v := rfl
      rw [hcc]
      have hγs := E.γpos
      have hC := hK.Clow
      have hMO := hK.MO
      calc 2 * cc E K v ≤ 2 * (K.Clow * Real.exp (K.u + (K.MY + 1)) / (E.F.gamma v * q)) := by
            linarith
        _ ≤ 2 * (K.Clow * Real.exp (K.u + (K.MY + 1)) / (E.γstar * q)) := by
            apply mul_le_mul_of_nonneg_left _ two_pos.le
            exact div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.exp_pos _).le)
              (mul_pos hγs hq) (mul_le_mul_of_nonneg_right hγ.le hq.le)
        _ = (2 * K.Clow / E.γstar * Real.exp (K.u + K.MY + 1)) / q := by
            rw [show K.u + (K.MY + 1) = K.u + K.MY + 1 by ring]
            field_simp
        _ ≤ K.MO / q := div_le_div_of_nonneg_right hMO hq.le
    · obtain ⟨hS, hnl⟩ := Jexc_mem hJ
      have hrr : E.rr K v = 1 := by rw [rr_S hS, if_pos hJ]
      rw [hrr, if_pos hJ]
      have hcs : E.cs K v = K.CH / q := by
        unfold cs
        rw [if_neg hnl]
      rw [hcs]
      obtain ⟨hδ0, -, hδ⟩ := hK.δ_spec
      have hL := (Lc_mem hK v).2
      have hCH := hK.CH
      calc 2 * (K.δ E.F.η * (K.CH / q) * Real.exp K.u * Real.exp (E.Lc K v))
          ≤ 2 * (K.δ E.F.η * (K.CH / q) * Real.exp K.u * Real.exp (K.R E.F.η)) := by
            apply mul_le_mul_of_nonneg_left _ two_pos.le
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL)
            exact mul_nonneg (mul_nonneg hδ0.le (div_nonneg hCH.le hq.le)) (Real.exp_pos _).le
        _ = (2 * K.δ E.F.η * K.CH * Real.exp (K.u + K.R E.F.η)) / q := by
            rw [Real.exp_add]
            ring
        _ ≤ 1 / q := div_le_div_of_nonneg_right hδ hq.le

/-- The root bound: the unrestricted sum at a core block is at most
`max(e² (D_0 B_u + 1), R)`. -/
theorem root_block (hK : Choice E K) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks) :
    ∑ z : Finset W × Finset W, E.price K β z ≤ K.Root E.F.η := by
  have hRoot : K.Root E.F.η = max (Real.exp 2 * (K.D0 * momentB K.Crel K.u + 1)) (K.R E.F.η) :=
    rfl
  rcases β with i | s
  · have hle := sum_price_le hK i univ
      (fun y => Real.exp 1 * gg E K i y.1 * (kk E K i y.2.1 * kk E K i y.2.2))
      (fun y => mul_nonneg (mul_nonneg (Real.exp_pos _).le (gg_nonneg hK i _))
        (mul_nonneg (kk_nonneg hK i _) (kk_nonneg hK i _)))
      (fun z _ => le_refl _)
    have hcomp : ∑ y : (Finset W × Finset W) × (Finset W × Finset W),
        Real.exp 1 * gg E K i y.1 * (kk E K i y.2.1 * kk E K i y.2.2) =
        (∑ a, Real.exp 1 * gg E K i a) *
          ((∑ A : Finset W, kk E K i A) * (∑ A : Finset W, kk E K i A)) := by
      rw [← sum_prod_mul (kk E K i) (kk E K i)
        (fun b : Finset W × Finset W => kk E K i b.1 * kk E K i b.2) (fun y => rfl)]
      exact sum_prod_mul (fun a => Real.exp 1 * gg E K i a)
        (fun b : Finset W × Finset W => kk E K i b.1 * kk E K i b.2) _ (fun y => rfl)
    rw [hcomp, ← mul_sum] at hle
    have hX' : ∑ a, gg E K i a ≤ K.D0 * momentB K.Crel K.u + 1 := island_free hK i
    have hP := kk_sq_le hK i
    have hP0 : 0 ≤ ∑ A : Finset W, kk E K i A := sum_nonneg fun A _ => kk_nonneg hK i A
    have hD := momentB_pos hK.Crel K.u
    have hD0 := hK.D0pos
    rw [hRoot]
    refine le_trans ?_ (le_max_left _ _)
    calc _ ≤ _ := hle
      _ ≤ Real.exp 1 * (K.D0 * momentB K.Crel K.u + 1) * Real.exp 1 := by
          apply mul_le_mul _ hP (mul_nonneg hP0 hP0)
            (mul_nonneg (Real.exp_pos _).le (by nlinarith))
          exact mul_le_mul_of_nonneg_left hX' (Real.exp_pos _).le
      _ = Real.exp 2 * (K.D0 * momentB K.Crel K.u + 1) := by
          rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
          ring
  · have h := hit_block hK hβ (v := s) (mem_singleton_self s)
    have hsplit : ∑ z : Finset W × Finset W, E.price K (Sum.inr s) z =
        ∑ z ∈ univ.filter (fun z : Finset W × Finset W => s ∈ rows z),
          E.price K (Sum.inr s) z := by
      rw [← sum_filter_add_sum_filter_not univ (fun z : Finset W × Finset W => s ∈ rows z)]
      have h0 : ∑ z ∈ univ.filter (fun z : Finset W × Finset W => ¬ s ∈ rows z),
          E.price K (Sum.inr s) z = 0 := sum_eq_zero fun z hz => by
        have hz' := (mem_filter.mp hz).2
        have h1 : ¬ (z = ({s}, ∅) ∨ z = (∅, {s})) := by
          rintro (rfl | rfl) <;> simp [rows] at hz'
        simp [price, wtD, wtB, h1]
      rw [h0, add_zero]
    rw [hsplit]
    have hq := q_pos_of E s
    have hq1 : (1 : ℝ) ≤ q := by
      have := E.F.degree s
      exact_mod_cast (show 1 ≤ q by omega)
    have hR := (rr_mem hK s).2
    have hR1 := hK.R_ge_one
    rw [hRoot]
    refine le_trans ?_ (le_max_right _ _)
    calc _ ≤ E.rr K s / q := h
      _ ≤ K.R E.F.η / q := div_le_div_of_nonneg_right hR hq.le
      _ ≤ K.R E.F.η := div_le_self (by linarith) hq1

theorem price_nonneg (hK : Choice E K) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) :
    0 ≤ E.price K β z ∧ 0 ≤ E.wtB K β z := by
  have hB : 0 ≤ E.wtB K β z := by
    rcases β with i | s
    · simp only [wtB]
      split_ifs
      · have := hK.D0pos
        have := islandWeight_nonneg (G := G) (q := q) hK.Crel (E.F.Y i)
          (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i)
        have := prod_nonneg fun s (_ : s ∈ rows z \ E.F.Y i) => cs_nonneg hK s
        positivity
      · exact le_refl _
    · simp only [wtB]
      split_ifs
      · exact cs_nonneg hK s
      · exact le_refl _
  refine ⟨?_, hB⟩
  have hD : 0 ≤ E.wtD K β z := by
    rcases β with i | s
    · exact hB
    · simp only [wtD]
      refine mul_nonneg ?_ hB
      split_ifs
      · exact hK.δ_spec.1.le
      · exact zero_le_one
  have hA : 0 ≤ E.allow K β z := by
    rcases β with i | s <;> simp only [allow] <;> positivity
  unfold price
  positivity

end Explorer

end Endpoint.External.Discovery
