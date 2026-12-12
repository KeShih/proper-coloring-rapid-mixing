import ColoringFiveQuarters.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Steps 3–5 of Theorem A and Remark 5.1

This file formalizes Steps 3–5 of Theorem A and Remark 5.1 of the paper:
1. **Ergodicity & Bochner-to-Poincaré** (`two_pow_le_Ω_card`, `Ω_card_ge_two`, `Lop_ker_const`,
   `bochner_to_poincare`).
2. **Reversible PSD Markov chains, spectral gap, and `L²`-to-`TV` mixing** (`markovApply`,
   `markovPow`, `tvDist`, `IsRevPSDChain`, `HasChainGap`, `tvDist_le_of_gap`, `heatBathKernel`,
   `heatBath_isRevPSD`, `heatBath_chain_gap_and_mixing`).
3. **Metropolis & Lazy Vigoda flip dynamics on `Ω(G, q)`** (`unifList`, `metropolisKernel`,
   `metropolis_isRevPSD`, `metropolis_gap`, `kempeCluster`, `kempeFlip`, `kempeFlip_mem_Ω`,
   `kempeFlip_invol`, `vigodaFlipKernel`, `lazyVigodaKernel`, `lazyVigoda_isRevPSD`,
   `lazyVigoda_gap`, `qColoring_mixing_of_gap`).
4. **Uniform marginals & multi-spin spectral independence** (`colorMarg`, `colorJointMarg`,
   `uniform_marginal_lower_bound`, `ColorSite`, `multiInfMatrix`, `multiInfSymm`,
   `spectral_independence_of_gap`).
5. **Remark 5.1: Extremality of `ζ = 7`** (`remark_extremality_zeta`, `remark_extremality_neg`).
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

/-! ### Section 1: Ergodicity and Bochner-to-Poincaré -/

section ErgodicityAndBochner

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Partial proper `L`-colorings supported on `S : Finset V`, encoded as `V → Option C`. -/
private def partialBox (L : V → Finset C) (S : Finset V) : Finset (V → Option C) :=
  Fintype.piFinset (fun v => if v ∈ S then (L v).image some else {none})

private def partialΩ (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (S : Finset V) : Finset (V → Option C) :=
  (partialBox L S).filter (fun σ => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → σ u ≠ σ v)

private lemma mem_partialΩ_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (S : Finset V) (σ : V → Option C) :
    σ ∈ partialΩ G L S ↔
      (∀ v, (v ∈ S → ∃ c ∈ L v, some c = σ v) ∧ (v ∉ S → σ v = none)) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → σ u ≠ σ v) := by
  simp only [partialΩ, partialBox, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ⟨fun hv => ?_, fun hv => ?_⟩, h2⟩
    · have := h1 v; simp only [hv, ↓reduceIte, Finset.mem_image] at this; exact this
    · have := h1 v; simp only [hv, ↓reduceIte, Finset.mem_singleton] at this; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, h2⟩
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Finset.mem_image]; exact (h1 v).1 hv
    · simp only [hv, ↓reduceIte, Finset.mem_singleton]; exact (h1 v).2 hv

private lemma two_pow_le_partialΩ_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (S : Finset V) :
    2 ^ S.card ≤ (partialΩ G L S).card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    refine Finset.card_pos.mpr ⟨fun _ => none, ?_⟩
    rw [mem_partialΩ_iff]
    simp
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, pow_succ']
    let availP : (V → Option C) → Finset C :=
      fun σ => (L v).filter (fun c => ∀ u ∈ S, G.Adj v u → σ u ≠ some c)
    have havailP_ge : ∀ σ : V → Option C, 2 ≤ (availP σ).card := by
      intro σ
      let used : Finset C :=
        (G.neighborFinset v).biUnion (fun u => Option.toFinset (σ u))
      have hused_le : used.card ≤ G.degree v := by
        calc
          used.card ≤ ∑ u ∈ G.neighborFinset v, (Option.toFinset (σ u)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := by
            refine Finset.sum_le_sum fun u _ => ?_
            cases σ u <;> simp
          _ = (G.neighborFinset v).card := by simp
          _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
      have hsub : (L v) \ used ⊆ availP σ := by
        intro c hc
        rw [Finset.mem_sdiff] at hc
        rw [Finset.mem_filter]
        refine ⟨hc.1, fun u _ hvu hEq => hc.2 ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨u, (G.mem_neighborFinset v u).mpr hvu, ?_⟩
        simp [hEq]
      have h1 : (L v).card - G.degree v ≤ (availP σ).card := by
        calc
          (L v).card - G.degree v ≤ (L v).card - used.card := Nat.sub_le_sub_left hused_le _
          _ ≤ ((L v) \ used).card := Finset.le_card_sdiff _ _
          _ ≤ (availP σ).card := Finset.card_le_card hsub
      have h2 := hL v
      omega
    let T := (partialΩ G L S).sigma availP
    let f : (Σ _ : V → Option C, C) → (V → Option C) :=
      fun p => Function.update p.1 v (some p.2)
    have hf_maps : ∀ p ∈ T, f p ∈ partialΩ G L (insert v S) := by
      rintro ⟨σ, c⟩ hp
      simp only [T, Finset.mem_sigma, availP, Finset.mem_filter] at hp
      rcases hp with ⟨hσ, hcL, hcAdj⟩
      rw [mem_partialΩ_iff] at hσ ⊢
      refine ⟨fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun u hu w hw huw => ?_⟩
      · by_cases hwv : w = v
        · subst hwv; exact ⟨c, hcL, by simp [f]⟩
        · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwv
          simpa [f, hwv] using (hσ.1 w).1 hwS
      · have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v S)
        have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
        simpa [f, hwv] using (hσ.1 w).2 hwS
      · by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := (G.ne_of_adj huw).symm
          have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwv
          simpa [f, hwv] using (hcAdj w hwS huw).symm
        · by_cases hwv : w = v
          · subst hwv
            have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left huv
            simpa [f, huv] using hcAdj u huS huw.symm
          · have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left huv
            have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwv
            simpa [f, huv, hwv] using hσ.2 u huS w hwS huw
    have hf_inj : Set.InjOn f T := by
      rintro ⟨σ₁, c₁⟩ h₁ ⟨σ₂, c₂⟩ h₂ hEq
      simp only [Finset.mem_coe, T, Finset.mem_sigma] at h₁ h₂
      have hc : c₁ = c₂ := by
        have := congrFun hEq v
        simpa [f] using this
      have hσ : σ₁ = σ₂ := by
        funext w
        by_cases hw : w = v
        · subst hw
          have h1' := (mem_partialΩ_iff G L S σ₁).mp h₁.1
          have h2' := (mem_partialΩ_iff G L S σ₂).mp h₂.1
          rw [(h1'.1 w).2 hv, (h2'.1 w).2 hv]
        · have := congrFun hEq w
          simpa [f, hw] using this
      subst hσ; subst hc; rfl
    have hcard_T : T.card ≤ (partialΩ G L (insert v S)).card := by
      calc
        T.card = (T.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (partialΩ G L (insert v S)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
    have hcard_T_ge : 2 * (partialΩ G L S).card ≤ T.card := by
      rw [Finset.card_sigma]
      calc
        2 * (partialΩ G L S).card = ∑ _σ ∈ partialΩ G L S, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ partialΩ G L S, (availP σ).card :=
          Finset.sum_le_sum fun σ _ => havailP_ge σ
    calc
      2 * 2 ^ S.card ≤ 2 * (partialΩ G L S).card := Nat.mul_le_mul_left 2 ih
      _ ≤ T.card := hcard_T_ge
      _ ≤ (partialΩ G L (insert v S)).card := hcard_T

/-- Greedy coloring gives at least `2 ^ |V|` proper `L`-colorings when `|L_v| ≥ deg(v) + 2`. -/
theorem two_pow_le_Ω_card {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    2 ^ Fintype.card V ≤ (Ω G L).card := by
  have h1 : 2 ^ Fintype.card V ≤ (partialΩ G L Finset.univ).card := by
    simpa [Finset.card_univ] using two_pow_le_partialΩ_card G L hL Finset.univ
  have hsub : partialΩ G L Finset.univ ⊆ (Ω G L).image (fun σ v => some (σ v)) := by
    intro τ hτ
    rw [mem_partialΩ_iff] at hτ
    have hex : ∀ v : V, ∃ c ∈ L v, some c = τ v := fun v => (hτ.1 v).1 (Finset.mem_univ v)
    let σ : V → C := fun v => Classical.choose (hex v)
    have hσ_spec : ∀ v : V, σ v ∈ L v ∧ some (σ v) = τ v :=
      fun v => Classical.choose_spec (hex v)
    rw [Finset.mem_image]
    refine ⟨σ, ?_, ?_⟩
    · rw [mem_Ω_iff]
      refine ⟨fun v => (hσ_spec v).1, fun u v huv hEq => ?_⟩
      have hne := hτ.2 u (Finset.mem_univ u) v (Finset.mem_univ v) huv
      rw [← (hσ_spec u).2, ← (hσ_spec v).2, hEq] at hne
      exact hne rfl
    · funext v
      exact (hσ_spec v).2
  calc
    2 ^ Fintype.card V ≤ (partialΩ G L Finset.univ).card := h1
    _ ≤ ((Ω G L).image (fun σ v => some (σ v))).card := Finset.card_le_card hsub
    _ ≤ (Ω G L).card := Finset.card_image_le

lemma Ω_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    (Ω G L).Nonempty := by
  refine Finset.card_pos.mp ?_
  have h := two_pow_le_Ω_card hL
  have hpos : 0 < 2 ^ Fintype.card V := pow_pos (by norm_num) _
  omega

/-- When `V` is nonempty and `|L_v| ≥ deg(v) + 2`, there are at least `2` proper colorings. -/
theorem Ω_card_ge_two {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [Nonempty V] (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    2 ≤ (Ω G L).card := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have h2 : 2 ≤ 2 ^ Fintype.card V := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) h1
  exact h2.trans (two_pow_le_Ω_card hL)

/-- Helper: recoloring every vertex in `S` away from a forbidden color `c₀`, keeping `f` unchanged
along every single-site heat-bath move. -/
private lemma recolor_avoid_set {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {f : (V → C) → ℝ}
    (hstep : ∀ v σ c, σ ∈ Ω G L → c ∈ avail G L σ v → f (recolor σ v c) = f σ)
    (c₀ : C) (S : Finset V) :
    ∀ σ₀ ∈ Ω G L, ∃ σ₁ ∈ Ω G L,
      f σ₁ = f σ₀ ∧ (∀ u ∈ S, σ₁ u ≠ c₀) ∧ (∀ w ∉ S, σ₁ w = σ₀ w) := by
  induction S using Finset.induction_on with
  | empty =>
    intro σ₀ hσ₀
    exact ⟨σ₀, hσ₀, rfl, by simp, fun _ _ => rfl⟩
  | @insert u S hu ih =>
    intro σ₀ hσ₀
    obtain ⟨σ₁, hσ₁, hf₁, havoid₁, hstay₁⟩ := ih σ₀ hσ₀
    have hav : 2 ≤ (avail G L σ₁ u).card := by
      have h1 := availCard_ge_sub_degree G L σ₁ u
      have h2 := hL u
      unfold availCard at h1
      omega
    have herase_pos : 0 < ((avail G L σ₁ u).erase c₀).card := by
      have hle : (avail G L σ₁ u).card - 1 ≤ ((avail G L σ₁ u).erase c₀).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp herase_pos
    rw [Finset.mem_erase] at hb
    refine ⟨recolor σ₁ u b, recolor_mem_Ω hσ₁ hb.2, ?_, ?_, ?_⟩
    · rw [hstep u σ₁ b hσ₁ hb.2, hf₁]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · simpa [recolor] using hb.1
      · have hwu : w ≠ u := fun h => hu (h ▸ hwS)
        simpa [recolor, hwu] using havoid₁ w hwS
    · intro w hw
      have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_insert_self u S)
      have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
      simpa [recolor, hwu] using hstay₁ w hwS

/-- Irreducibility / ergodicity of heat-bath Glauber dynamics: if `|L_v| ≥ deg(v) + 2` for all `v`,
then `ker(L_G)` consists solely of functions constant on `Ω G L`. -/
theorem Lop_ker_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {f : (V → C) → ℝ}
    (hf : finInner (Ω G L) f (Lop G L f) = 0) :
    ∀ σ ∈ Ω G L, ∀ τ ∈ Ω G L, f σ = f τ := by
  have hΩ_pos : (0 : ℝ) < ((Ω G L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Ω_nonempty hL))
  have hQv_zero : ∀ v : V, ∀ σ ∈ Ω G L, Qv G L v f σ = 0 := by
    rw [finInner_Lop_eq_sum_normSq] at hf
    intro v σ hσ
    have hv0 : finNormSq (Ω G L) (Qv G L v f) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => finNormSq_nonneg _ _).mp hf v (Finset.mem_univ v)
    unfold finNormSq finInner finE at hv0
    have hsum0 : ∑ τ ∈ Ω G L, Qv G L v f τ * Qv G L v f τ = 0 := by
      have := (div_eq_zero_iff.mp hv0).resolve_right hΩ_pos.ne'
      exact this
    have hterm0 : Qv G L v f σ * Qv G L v f σ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => mul_self_nonneg _).mp hsum0 σ hσ
    exact mul_self_eq_zero.mp hterm0
  have hstep : ∀ v σ c, σ ∈ Ω G L → c ∈ avail G L σ v → f (recolor σ v c) = f σ := by
    intro v σ c hσ hc
    have h1 : Qv G L v f σ = 0 := hQv_zero v σ hσ
    have h2 : Qv G L v f (recolor σ v c) = 0 := hQv_zero v (recolor σ v c) (recolor_mem_Ω hσ hc)
    unfold Qv at h1 h2
    rw [Pv_recolor_same] at h2
    linarith
  intro σ hσ τ hτ
  let ham : (V → C) → ℕ := fun σ' => (Finset.univ.filter (fun v : V => σ' v ≠ τ v)).card
  induction hd : ham σ using Nat.strong_induction_on generalizing σ with
  | ind d ih =>
    by_cases h0 : d = 0
    · subst h0
      have hemp : Finset.univ.filter (fun v : V => σ v ≠ τ v) = ∅ :=
        Finset.card_eq_zero.mp hd
      have heq : σ = τ := by
        ext v
        by_contra hne
        have hv : v ∈ Finset.univ.filter (fun w : V => σ w ≠ τ w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        rw [hemp] at hv
        exact Finset.notMem_empty v hv
      rw [heq]
    · have hne : (Finset.univ.filter (fun v : V => σ v ≠ τ v)).Nonempty := by
        dsimp only [ham] at hd
        exact Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hv_diff : σ v ≠ τ v := (Finset.mem_filter.mp hv).2
      let B : Finset V := (G.neighborFinset v).filter (fun u => σ u = τ v)
      obtain ⟨σ₁, hσ₁, hf₁, havoid₁, hstay₁⟩ := recolor_avoid_set hL hstep (τ v) B σ hσ
      have hτv_avail : τ v ∈ avail G L σ₁ v := by
        rw [avail, Finset.mem_filter]
        refine ⟨(mem_Ω_iff G L τ).mp hτ |>.1 v, fun u huv => ?_⟩
        by_cases huB : u ∈ B
        · exact havoid₁ u huB
        · rw [hstay₁ u huB]
          intro hEq
          exact huB (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv, hEq⟩)
      let σ₂ : V → C := recolor σ₁ v (τ v)
      have hσ₂ : σ₂ ∈ Ω G L := recolor_mem_Ω hσ₁ hτv_avail
      have hf₂ : f σ₂ = f σ := by
        rw [show f σ₂ = f σ₁ from hstep v σ₁ (τ v) hσ₁ hτv_avail, hf₁]
      have hsub : Finset.univ.filter (fun w : V => σ₂ w ≠ τ w) ⊂
          Finset.univ.filter (fun w : V => σ w ≠ τ w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun hEq => ?_⟩
        · rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ w, ?_⟩
          have hwv : w ≠ v := by
            intro h
            subst h
            exact hw.2 (by simp [σ₂, recolor])
          by_cases hwB : w ∈ B
          · rw [Finset.mem_filter] at hwB
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwB.1
            have hτ_ne : τ v ≠ τ w := ((mem_Ω_iff G L τ).mp hτ).2 v w hvw
            rwa [hwB.2]
          · have hsame : σ₂ w = σ w := by
              simp only [σ₂, recolor, Function.update_of_ne hwv]
              exact hstay₁ w hwB
            rw [← hsame]
            exact hw.2
        · have hv2 : v ∈ Finset.univ.filter (fun w : V => σ₂ w ≠ τ w) := by
            rw [hEq]; exact hv
          rw [Finset.mem_filter] at hv2
          exact hv2.2 (by simp [σ₂, recolor])
      have hlt : ham σ₂ < d := by
        rw [← hd]
        exact Finset.card_lt_card hsub
      rw [← hf₂]
      exact ih (ham σ₂) hlt σ₂ hσ₂ rfl

/-! Helper linearity & self-adjointness lemmas for `Lop`. -/

lemma Pv_congr {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (v : V) {f g : (V → C) → ℝ} (hfg : ∀ σ ∈ Ω G L, f σ = g σ)
    {σ : V → C} (hσ : σ ∈ Ω G L) :
    Pv G L v f σ = Pv G L v g σ := by
  unfold Pv
  congr 1
  exact Finset.sum_congr rfl fun c hc => hfg _ (recolor_mem_Ω hσ hc)

lemma Pv_add (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Pv G L v (fun τ => f τ + g τ) σ = Pv G L v f σ + Pv G L v g σ := by
  unfold Pv
  rw [Finset.sum_add_distrib, add_div]

lemma Pv_sub (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Pv G L v (fun τ => f τ - g τ) σ = Pv G L v f σ - Pv G L v g σ := by
  unfold Pv
  rw [Finset.sum_sub_distrib, sub_div]

lemma Pv_smul (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (c : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Pv G L v (fun τ => c * f τ) σ = c * Pv G L v f σ := by
  unfold Pv
  rw [← Finset.mul_sum, mul_div_assoc]

lemma Pv_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) (c : ℝ) :
    Pv G L v (fun _ => c) σ = c := by
  unfold Pv availCard
  have hpos : ((avail G L σ v).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

lemma Qv_congr {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (v : V) {f g : (V → C) → ℝ} (hfg : ∀ σ ∈ Ω G L, f σ = g σ)
    {σ : V → C} (hσ : σ ∈ Ω G L) :
    Qv G L v f σ = Qv G L v g σ := by
  unfold Qv
  rw [hfg σ hσ, Pv_congr v hfg hσ]

lemma Qv_add (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Qv G L v (fun τ => f τ + g τ) σ = Qv G L v f σ + Qv G L v g σ := by
  unfold Qv
  rw [Pv_add]
  ring

lemma Qv_smul (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (c : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Qv G L v (fun τ => c * f τ) σ = c * Qv G L v f σ := by
  unfold Qv
  rw [Pv_smul]
  ring

lemma Qv_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) (c : ℝ) :
    Qv G L v (fun _ => c) σ = 0 := by
  unfold Qv
  rw [Pv_const hσ, sub_self]

lemma Qv_sub_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (v : V) (f : (V → C) → ℝ) (c : ℝ) :
    Qv G L v (fun τ => f τ - c) σ = Qv G L v f σ := by
  unfold Qv
  rw [Pv_sub, Pv_const hσ]
  ring

lemma Lop_congr {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {f g : (V → C) → ℝ} (hfg : ∀ σ ∈ Ω G L, f σ = g σ)
    {σ : V → C} (hσ : σ ∈ Ω G L) :
    Lop G L f σ = Lop G L g σ :=
  Finset.sum_congr rfl fun v _ => Qv_congr v hfg hσ

lemma Lop_add (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f g : (V → C) → ℝ) (σ : V → C) :
    Lop G L (fun τ => f τ + g τ) σ = Lop G L f σ + Lop G L g σ := by
  unfold Lop
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => Qv_add G L v f g σ

lemma Lop_smul (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (c : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Lop G L (fun τ => c * f τ) σ = c * Lop G L f σ := by
  unfold Lop
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => Qv_smul G L v c f σ

lemma Lop_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (c : ℝ) :
    Lop G L (fun _ => c) σ = 0 := by
  unfold Lop
  exact Finset.sum_eq_zero fun v _ => Qv_const hσ v c

lemma Lop_sub_const {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω G L) (f : (V → C) → ℝ) (c : ℝ) :
    Lop G L (fun τ => f τ - c) σ = Lop G L f σ :=
  Finset.sum_congr rfl fun v _ => Qv_sub_const hσ v f c

lemma finE_congr {α : Type*} (S : Finset α) {f g : α → ℝ} (hfg : ∀ x ∈ S, f x = g x) :
    finE S f = finE S g := by
  unfold finE
  congr 1
  exact Finset.sum_congr rfl hfg

lemma finInner_congr {α : Type*} (S : Finset α) {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : ∀ x ∈ S, f₁ x = f₂ x) (hg : ∀ x ∈ S, g₁ x = g₂ x) :
    finInner S f₁ g₁ = finInner S f₂ g₂ :=
  finE_congr S fun x hx => by rw [hf x hx, hg x hx]

lemma finInner_Lop_selfAdj (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f g : (V → C) → ℝ) :
    finInner (Ω G L) g (Lop G L f) = finInner (Ω G L) (Lop G L g) f := by
  unfold finInner Lop finE
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Ω G L)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := finInner_Qv_selfAdj G L v f g
  unfold finInner finE at h
  by_cases hcard : (Ω G L).card = 0
  · have hemp : Ω G L = ∅ := Finset.card_eq_zero.mp hcard
    simp [hemp]
  · have hne : ((Ω G L).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    exact (div_left_inj' hne).mp h

lemma finE_Lop (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    finE (Ω G L) (Lop G L f) = 0 := by
  have h1 : finE (Ω G L) (Lop G L f) = finInner (Ω G L) (fun _ => 1) (Lop G L f) := by
    unfold finInner
    exact finE_congr _ fun _ _ => (one_mul _).symm
  rw [h1, finInner_Lop_selfAdj]
  unfold finInner finE
  have hzero : ∑ σ ∈ Ω G L, Lop G L (fun _ => 1) σ * f σ = 0 :=
    Finset.sum_eq_zero fun σ hσ => by rw [Lop_const hσ, zero_mul]
  rw [hzero, zero_div]

lemma finInner_Lop_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    0 ≤ finInner (Ω G L) f (Lop G L f) := by
  rw [finInner_Lop_eq_sum_normSq]
  exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _

/-- Cauchy–Schwarz for the positive semidefinite Dirichlet form `⟨f, L_G g⟩`. -/
lemma finInner_Lop_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (f g : (V → C) → ℝ) :
    (finInner (Ω G L) f (Lop G L g)) ^ 2 ≤
      finInner (Ω G L) f (Lop G L f) * finInner (Ω G L) g (Lop G L g) := by
  have hquad : ∀ t : ℝ,
      0 ≤ finInner (Ω G L) f (Lop G L f) +
        2 * t * finInner (Ω G L) f (Lop G L g) +
        t ^ 2 * finInner (Ω G L) g (Lop G L g) := by
    intro t
    have hnn := finInner_Lop_nonneg G L (fun σ => f σ + t * g σ)
    have hexp :
        finInner (Ω G L) (fun σ => f σ + t * g σ) (Lop G L (fun σ => f σ + t * g σ)) =
          finInner (Ω G L) f (Lop G L f) +
            2 * t * finInner (Ω G L) f (Lop G L g) +
            t ^ 2 * finInner (Ω G L) g (Lop G L g) := by
      have hLfg : ∀ σ, Lop G L (fun τ => f τ + t * g τ) σ =
          Lop G L f σ + t * Lop G L g σ := fun σ => by rw [Lop_add, Lop_smul]
      have h1 : finInner (Ω G L) (fun σ => f σ + t * g σ) (Lop G L (fun σ => f σ + t * g σ)) =
          finInner (Ω G L) f (Lop G L f) + t * finInner (Ω G L) f (Lop G L g) +
          t * finInner (Ω G L) g (Lop G L f) + t ^ 2 * finInner (Ω G L) g (Lop G L g) := by
        unfold finInner
        have hfun : (fun σ => (f σ + t * g σ) * Lop G L (fun τ => f τ + t * g τ) σ) =
            (fun σ => f σ * Lop G L f σ + t * (f σ * Lop G L g σ) +
              t * (g σ * Lop G L f σ) + t ^ 2 * (g σ * Lop G L g σ)) := by
          ext σ; rw [hLfg]; ring
        rw [hfun, finE_add, finE_add, finE_add, finE_smul, finE_smul, finE_smul]
      rw [h1, finInner_Lop_selfAdj G L f g, finInner_comm (Ω G L) (Lop G L g) f]
      ring
    linarith
  by_cases hg : finInner (Ω G L) g (Lop G L g) = 0
  · rw [hg, mul_zero]
    have h0 : finInner (Ω G L) f (Lop G L g) = 0 := by
      by_contra hne
      have h1 := hquad (-(finInner (Ω G L) f (Lop G L f) + 1) /
        (2 * finInner (Ω G L) f (Lop G L g)))
      rw [hg, mul_zero, add_zero] at h1
      have h2 : 2 * (-(finInner (Ω G L) f (Lop G L f) + 1) /
          (2 * finInner (Ω G L) f (Lop G L g))) * finInner (Ω G L) f (Lop G L g) =
          -(finInner (Ω G L) f (Lop G L f) + 1) := by
        field_simp [hne]
      linarith
    simp [h0]
  · have hgpos : 0 < finInner (Ω G L) g (Lop G L g) :=
      lt_of_le_of_ne (finInner_Lop_nonneg G L g) (Ne.symm hg)
    have h1 := hquad (-finInner (Ω G L) f (Lop G L g) / finInner (Ω G L) g (Lop G L g))
    have h2 : finInner (Ω G L) f (Lop G L f) +
        2 * (-finInner (Ω G L) f (Lop G L g) / finInner (Ω G L) g (Lop G L g)) *
          finInner (Ω G L) f (Lop G L g) +
        (-finInner (Ω G L) f (Lop G L g) / finInner (Ω G L) g (Lop G L g)) ^ 2 *
          finInner (Ω G L) g (Lop G L g) =
        (finInner (Ω G L) f (Lop G L f) * finInner (Ω G L) g (Lop G L g) -
          (finInner (Ω G L) f (Lop G L g)) ^ 2) / finInner (Ω G L) g (Lop G L g) := by
      field_simp [hgpos.ne']
      ring
    rw [h2] at h1
    have h3 : 0 ≤ finInner (Ω G L) f (Lop G L f) * finInner (Ω G L) g (Lop G L g) -
        (finInner (Ω G L) f (Lop G L g)) ^ 2 := by
      have := mul_nonneg h1 hgpos.le
      rwa [div_mul_cancel₀ _ hgpos.ne'] at this
    linarith

/-- Extend a function on `{σ // σ ∈ Ω G L}` by `0` outside `Ω G L`. -/
private noncomputable def extΩ (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : {σ : V → C // σ ∈ Ω G L} → ℝ) (σ : V → C) : ℝ :=
  if h : σ ∈ Ω G L then u ⟨σ, h⟩ else 0

/-- **Bochner-to-Poincaré** (Step 3 of Theorem A): under `|L_v| ≥ deg(v) + 2`, the Bochner
inequality `κ ⟨f, L_G f⟩ ≤ ‖L_G f‖²` implies the unit-rate Poincaré inequality `HasUnitRateGap G L κ`. -/
theorem bochner_to_poincare {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {κ : ℝ} (hκ : 0 < κ)
    (hBochner : ∀ f : (V → C) → ℝ,
      κ * finInner (Ω G L) f (Lop G L f) ≤ finNormSq (Ω G L) (Lop G L f)) :
    HasUnitRateGap G L κ := by
  have hΩ : (Ω G L).Nonempty := Ω_nonempty hL
  let W : Submodule ℝ ({σ : V → C // σ ∈ Ω G L} → ℝ) :=
    { carrier := {u | finE (Ω G L) (extΩ G L u) = 0}
      zero_mem' := by
        show finE (Ω G L) (extΩ G L 0) = 0
        rw [finE_congr (Ω G L) (g := fun _ => 0) fun σ hσ => by simp [extΩ, hσ]]
        exact finE_const _ hΩ 0
      add_mem' := by
        intro a b ha hb
        show finE (Ω G L) (extΩ G L (a + b)) = 0
        rw [finE_congr (Ω G L) (g := fun σ => extΩ G L a σ + extΩ G L b σ)
          fun σ hσ => by simp [extΩ, hσ], finE_add, ha, hb, add_zero]
      smul_mem' := by
        intro c a ha
        show finE (Ω G L) (extΩ G L (c • a)) = 0
        rw [finE_congr (Ω G L) (g := fun σ => c * extΩ G L a σ)
          fun σ hσ => by simp [extΩ, hσ], finE_smul, ha, mul_zero] }
  let Llin : W →ₗ[ℝ] W :=
    { toFun := fun u =>
        ⟨fun σ => Lop G L (extΩ G L u.1) σ.1, by
          show finE (Ω G L) (extΩ G L (fun σ => Lop G L (extΩ G L u.1) σ.1)) = 0
          rw [finE_congr (Ω G L) (g := Lop G L (extΩ G L u.1)) fun σ hσ => by simp [extΩ, hσ]]
          exact finE_Lop G L _⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext σ
        change Lop G L (extΩ G L (a.1 + b.1)) σ.1 =
          Lop G L (extΩ G L a.1) σ.1 + Lop G L (extΩ G L b.1) σ.1
        rw [Lop_congr (g := fun τ => extΩ G L a.1 τ + extΩ G L b.1 τ)
          (fun τ hτ => by simp [extΩ, hτ]) σ.2, Lop_add]
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext σ
        change Lop G L (extΩ G L (c • a.1)) σ.1 = c * Lop G L (extΩ G L a.1) σ.1
        rw [Lop_congr (g := fun τ => c * extΩ G L a.1 τ)
          (fun τ hτ => by simp [extΩ, hτ]) σ.2, Lop_smul] }
  have hLinj : Function.Injective Llin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hzero : ∀ σ ∈ Ω G L, Lop G L (extΩ G L u.1) σ = 0 := by
      intro σ hσ
      have := congrFun (congrArg Subtype.val hu) ⟨σ, hσ⟩
      simpa [Llin] using this
    have hdir : finInner (Ω G L) (extΩ G L u.1) (Lop G L (extΩ G L u.1)) = 0 := by
      unfold finInner
      rw [finE_congr (Ω G L) (g := fun _ => 0) fun σ hσ => by simp [hzero σ hσ]]
      exact finE_const _ hΩ 0
    have hconst := Lop_ker_const hL hdir
    obtain ⟨σ₀, hσ₀⟩ := hΩ
    have hu0 : finE (Ω G L) (extΩ G L u.1) = 0 := u.2
    have hmean : extΩ G L u.1 σ₀ = 0 := by
      have h1 : finE (Ω G L) (extΩ G L u.1) = finE (Ω G L) (fun _ => extΩ G L u.1 σ₀) :=
        finE_congr _ fun σ hσ => hconst σ hσ σ₀ hσ₀
      rw [finE_const _ ⟨σ₀, hσ₀⟩] at h1
      linarith
    apply Subtype.ext
    funext σ
    have hval := hconst σ.1 σ.2 σ₀ hσ₀
    rw [hmean] at hval
    simpa [extΩ, σ.2] using hval
  have hLsurj : Function.Surjective Llin :=
    LinearMap.injective_iff_surjective.mp hLinj
  intro g
  let g0 : (V → C) → ℝ := fun σ => g σ - finE (Ω G L) g
  let y : W :=
    ⟨fun σ => g0 σ.1, by
      show finE (Ω G L) (extΩ G L (fun σ => g0 σ.1)) = 0
      rw [finE_congr (Ω G L) (g := g0) fun σ hσ => by simp [extΩ, hσ]]
      dsimp only [g0]
      rw [finE_sub, finE_const _ hΩ, sub_self]⟩
  obtain ⟨x, hx⟩ := hLsurj y
  let fx : (V → C) → ℝ := extΩ G L x.1
  let fy : (V → C) → ℝ := extΩ G L y.1
  have hLfx : ∀ σ ∈ Ω G L, Lop G L fx σ = g0 σ := by
    intro σ hσ
    have h1 := congrFun (congrArg Subtype.val hx) ⟨σ, hσ⟩
    simpa [Llin, fx, y] using h1
  have hfy_eq : ∀ σ ∈ Ω G L, fy σ = g0 σ := fun σ hσ => by simp [fy, y, extΩ, hσ]
  have hvar_eq : finInner (Ω G L) fx (Lop G L fy) = finVar (Ω G L) g := by
    rw [finInner_Lop_selfAdj]
    unfold finVar finNormSq
    exact finInner_congr _ hLfx hfy_eq
  have hnorm_eq : finNormSq (Ω G L) (Lop G L fx) = finVar (Ω G L) g := by
    unfold finVar finNormSq
    exact finInner_congr _ hLfx hLfx
  have hdir_eq : finInner (Ω G L) fy (Lop G L fy) = finInner (Ω G L) g (Lop G L g) := by
    have h1 : finInner (Ω G L) fy (Lop G L fy) = finInner (Ω G L) g0 (Lop G L g0) :=
      finInner_congr _ hfy_eq fun σ hσ => Lop_congr hfy_eq hσ
    rw [h1]
    have h2 : finInner (Ω G L) g0 (Lop G L g0) = finInner (Ω G L) g0 (Lop G L g) :=
      finInner_congr _ (fun _ _ => rfl) fun σ hσ => Lop_sub_const hσ g _
    rw [h2, finInner_Lop_selfAdj]
    have h3 : finInner (Ω G L) (Lop G L g0) g = finInner (Ω G L) (Lop G L g) g :=
      finInner_congr _ (fun σ hσ => Lop_sub_const hσ g _) (fun _ _ => rfl)
    rw [h3, ← finInner_Lop_selfAdj]
  have hCS := finInner_Lop_sq_le G L fx fy
  rw [hvar_eq, hdir_eq] at hCS
  have hB := hBochner fx
  rw [hnorm_eq] at hB
  by_cases hvar0 : finVar (Ω G L) g = 0
  · rw [hvar0, mul_zero]
    exact finInner_Lop_nonneg G L g
  · have hvar_pos : 0 < finVar (Ω G L) g :=
      lt_of_le_of_ne (finVar_nonneg _ _) (Ne.symm hvar0)
    have hmul : κ * (finVar (Ω G L) g) ^ 2 ≤
        finVar (Ω G L) g * finInner (Ω G L) g (Lop G L g) := by
      calc
        κ * (finVar (Ω G L) g) ^ 2
            ≤ κ * (finInner (Ω G L) fx (Lop G L fx) * finInner (Ω G L) g (Lop G L g)) :=
              mul_le_mul_of_nonneg_left hCS hκ.le
        _ = (κ * finInner (Ω G L) fx (Lop G L fx)) * finInner (Ω G L) g (Lop G L g) := by ring
        _ ≤ finVar (Ω G L) g * finInner (Ω G L) g (Lop G L g) :=
              mul_le_mul_of_nonneg_right hB (finInner_Lop_nonneg G L g)
    nlinarith

end ErgodicityAndBochner

/-! ### Section 2: Reversible PSD Markov Chains, Spectral Gap, and `L²`-to-`TV` Mixing -/

section ReversibleMarkov

variable {α : Type*} [DecidableEq α]

/-- Action `(M f)(x) = ∑_{y ∈ Ω₀} M(x, y) f(y)` of a Markov kernel `M` on `Ω₀`. -/
noncomputable def markovApply (Ω₀ : Finset α) (M : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ Ω₀, M x y * f y

/-- Discrete-time `t`-step transition kernel `M^t` on `Ω₀`. -/
noncomputable def markovPow (Ω₀ : Finset α) (M : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ Ω₀, M x z * markovPow Ω₀ M t z y

/-- Total-variation distance from `Unif(Ω₀)`. -/
noncomputable def tvDist (Ω₀ : Finset α) (p : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ Ω₀, |p y - (1 : ℝ) / (Ω₀.card : ℝ)|

/-- A uniform-reversible, positive semidefinite Markov chain on `Ω₀`. -/
structure IsRevPSDChain (Ω₀ : Finset α) (M : α → α → ℝ) : Prop where
  nonneg : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, 0 ≤ M x y
  row_sum : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y = 1
  symm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, M x y = M y x
  psd : ∀ f : α → ℝ, 0 ≤ finInner Ω₀ f (markovApply Ω₀ M f)

/-- Spectral gap lower bound `gap(M) ≥ γ` on `Unif(Ω₀)`. -/
def HasChainGap (Ω₀ : Finset α) (M : α → α → ℝ) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * finVar Ω₀ f ≤ finInner Ω₀ f (fun x => f x - markovApply Ω₀ M f x)

omit [DecidableEq α] in
lemma markovApply_congr (Ω₀ : Finset α) (M : α → α → ℝ) {f g : α → ℝ}
    (hfg : ∀ y ∈ Ω₀, f y = g y) (x : α) :
    markovApply Ω₀ M f x = markovApply Ω₀ M g x :=
  Finset.sum_congr rfl fun y hy => by rw [hfg y hy]

omit [DecidableEq α] in
lemma markovApply_add (Ω₀ : Finset α) (M : α → α → ℝ) (f g : α → ℝ) (x : α) :
    markovApply Ω₀ M (fun y => f y + g y) x = markovApply Ω₀ M f x + markovApply Ω₀ M g x := by
  unfold markovApply
  simp_rw [mul_add, Finset.sum_add_distrib]

omit [DecidableEq α] in
lemma markovApply_smul (Ω₀ : Finset α) (M : α → α → ℝ) (c : ℝ) (f : α → ℝ) (x : α) :
    markovApply Ω₀ M (fun y => c * f y) x = c * markovApply Ω₀ M f x := by
  unfold markovApply
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq α] in
lemma markovApply_symm {Ω₀ : Finset α} {M : α → α → ℝ}
    (hsymm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, M x y = M y x) (f g : α → ℝ) :
    finInner Ω₀ f (markovApply Ω₀ M g) = finInner Ω₀ (markovApply Ω₀ M f) g := by
  unfold finInner finE markovApply
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
  rw [hsymm x hx y hy]
  ring

omit [DecidableEq α] in
lemma finE_markovApply {Ω₀ : Finset α} {M : α → α → ℝ}
    (hrow : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y = 1)
    (hsymm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, M x y = M y x) (f : α → ℝ) :
    finE Ω₀ (markovApply Ω₀ M f) = finE Ω₀ f := by
  unfold finE markovApply
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_mul]
  have hcol : ∑ x ∈ Ω₀, M x y = 1 := by
    rw [Finset.sum_congr rfl fun x hx => hsymm x hx y hy]
    exact hrow y hy
  rw [hcol, one_mul]

omit [DecidableEq α] in
/-- Dirichlet form identity for a uniform-reversible chain:
`⟨f, (I - M) f⟩ = (1 / (2 |Ω₀|)) ∑_{x, y ∈ Ω₀} M(x, y) (f(x) - f(y))²`. -/
lemma rev_dirichlet_eq_sum_sq {Ω₀ : Finset α} {M : α → α → ℝ}
    (hrow : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y = 1)
    (hsymm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, M x y = M y x) (f : α → ℝ) :
    finInner Ω₀ f (fun x => f x - markovApply Ω₀ M f x) =
      (∑ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y * (f x - f y) ^ 2) / (2 * (Ω₀.card : ℝ)) := by
  unfold finInner finE markovApply
  have hsum :
      ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y * (f x - f y) ^ 2 =
        2 * ∑ x ∈ Ω₀, f x * (f x - ∑ y ∈ Ω₀, M x y * f y) := by
    have hexp : ∀ x y, M x y * (f x - f y) ^ 2 =
        M x y * f x ^ 2 - 2 * (f x * (M x y * f y)) + M x y * f y ^ 2 := fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y * f x ^ 2 = ∑ x ∈ Ω₀, f x ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_mul, hrow x hx, one_mul]
    have h2 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y * f y ^ 2 = ∑ y ∈ Ω₀, f y ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_mul]
      have hcol : ∑ x ∈ Ω₀, M x y = 1 := by
        rw [Finset.sum_congr rfl fun x hx => hsymm x hx y hy]
        exact hrow y hy
      rw [hcol, one_mul]
    have h3 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, 2 * (f x * (M x y * f y)) =
        2 * ∑ x ∈ Ω₀, f x * ∑ y ∈ Ω₀, M x y * f y := by
      simp_rw [← Finset.mul_sum]
    rw [h1, h2, h3]
    have h4 : ∑ x ∈ Ω₀, f x * (f x - ∑ y ∈ Ω₀, M x y * f y) =
        ∑ x ∈ Ω₀, f x ^ 2 - ∑ x ∈ Ω₀, f x * ∑ y ∈ Ω₀, M x y * f y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
    ring
  rw [hsum]
  by_cases hcard : Ω₀.card = 0
  · simp [hcard]
  · have hne : (Ω₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    field_simp [hne]

/-- Lazy chain PSD identity: for any symmetric stochastic kernel `K`, `(1/2)(I + K)` is PSD. -/
lemma lazy_psd_of_rev {Ω₀ : Finset α} {K : α → α → ℝ}
    (hnn : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, 0 ≤ K x y)
    (hrow : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, K x y = 1)
    (hsymm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, K x y = K y x) (f : α → ℝ) :
    0 ≤ finInner Ω₀ f (markovApply Ω₀ (fun x y => (1 / 2 : ℝ) * ((if x = y then 1 else 0) + K x y)) f) := by
  have hsum :
      ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, K x y * (f x + f y) ^ 2 =
        2 * ∑ x ∈ Ω₀, f x * (f x + markovApply Ω₀ K f x) := by
    unfold markovApply
    have hexp : ∀ x y, K x y * (f x + f y) ^ 2 =
        K x y * f x ^ 2 + 2 * (f x * (K x y * f y)) + K x y * f y ^ 2 := fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, K x y * f x ^ 2 = ∑ x ∈ Ω₀, f x ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_mul, hrow x hx, one_mul]
    have h2 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, K x y * f y ^ 2 = ∑ y ∈ Ω₀, f y ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_mul]
      have hcol : ∑ x ∈ Ω₀, K x y = 1 := by
        rw [Finset.sum_congr rfl fun x hx => hsymm x hx y hy]
        exact hrow y hy
      rw [hcol, one_mul]
    have h3 : ∑ x ∈ Ω₀, ∑ y ∈ Ω₀, 2 * (f x * (K x y * f y)) =
        2 * ∑ x ∈ Ω₀, f x * ∑ y ∈ Ω₀, K x y * f y := by
      simp_rw [← Finset.mul_sum]
    rw [h1, h2, h3]
    have h4 : ∑ x ∈ Ω₀, f x * (f x + ∑ y ∈ Ω₀, K x y * f y) =
        ∑ x ∈ Ω₀, f x ^ 2 + ∑ x ∈ Ω₀, f x * ∑ y ∈ Ω₀, K x y * f y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
    ring
  have happ : ∀ x ∈ Ω₀,
      markovApply Ω₀ (fun x y => (1 / 2 : ℝ) * ((if x = y then 1 else 0) + K x y)) f x =
        (1 / 2 : ℝ) * (f x + markovApply Ω₀ K f x) := by
    intro x hx
    unfold markovApply
    simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    congr 1
    simp [hx]
  have hinner :
      finInner Ω₀ f (markovApply Ω₀ (fun x y => (1 / 2 : ℝ) * ((if x = y then 1 else 0) + K x y)) f) =
        (∑ x ∈ Ω₀, ∑ y ∈ Ω₀, K x y * (f x + f y) ^ 2) / (4 * (Ω₀.card : ℝ)) := by
    rw [finInner_congr Ω₀ (fun _ _ => rfl) happ]
    unfold finInner finE
    have hmul : ∑ x ∈ Ω₀, f x * ((1 / 2 : ℝ) * (f x + markovApply Ω₀ K f x)) =
        (1 / 2 : ℝ) * ∑ x ∈ Ω₀, f x * (f x + markovApply Ω₀ K f x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hmul, hsum]
    by_cases hcard : Ω₀.card = 0
    · simp [hcard]
    · have hne : (Ω₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      field_simp [hne]
      ring
  rw [hinner]
  exact div_nonneg
    (Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      mul_nonneg (hnn x hx y hy) (sq_nonneg _))
    (by positivity)

/-- Dirichlet form comparison between uniform-reversible chains with pointwise-ordered off-diagonal
transition probabilities. -/
lemma rev_dirichlet_mono {Ω₀ : Finset α} {K₁ K₂ : α → α → ℝ}
    (hrow₁ : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, K₁ x y = 1)
    (hsymm₁ : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, K₁ x y = K₁ y x)
    (hrow₂ : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, K₂ x y = 1)
    (hsymm₂ : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, K₂ x y = K₂ y x)
    (hle : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, x ≠ y → K₁ x y ≤ K₂ x y) (f : α → ℝ) :
    finInner Ω₀ f (fun x => f x - markovApply Ω₀ K₁ f x) ≤
      finInner Ω₀ f (fun x => f x - markovApply Ω₀ K₂ f x) := by
  rw [rev_dirichlet_eq_sum_sq hrow₁ hsymm₁, rev_dirichlet_eq_sum_sq hrow₂ hsymm₂]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · exact mul_le_mul_of_nonneg_right (hle x hx y hy hxy) (sq_nonneg _)

omit [DecidableEq α] in
/-- Cauchy–Schwarz for the PSD form `⟨f, M g⟩`. -/
lemma finInner_markovApply_sq_le {Ω₀ : Finset α} {M : α → α → ℝ}
    (hM : IsRevPSDChain Ω₀ M) (f g : α → ℝ) :
    (finInner Ω₀ f (markovApply Ω₀ M g)) ^ 2 ≤
      finInner Ω₀ f (markovApply Ω₀ M f) * finInner Ω₀ g (markovApply Ω₀ M g) := by
  have hquad : ∀ t : ℝ,
      0 ≤ finInner Ω₀ f (markovApply Ω₀ M f) +
        2 * t * finInner Ω₀ f (markovApply Ω₀ M g) +
        t ^ 2 * finInner Ω₀ g (markovApply Ω₀ M g) := by
    intro t
    have hnn := hM.psd (fun x => f x + t * g x)
    have hexp :
        finInner Ω₀ (fun x => f x + t * g x) (markovApply Ω₀ M (fun x => f x + t * g x)) =
          finInner Ω₀ f (markovApply Ω₀ M f) +
            2 * t * finInner Ω₀ f (markovApply Ω₀ M g) +
            t ^ 2 * finInner Ω₀ g (markovApply Ω₀ M g) := by
      have h1 : finInner Ω₀ (fun x => f x + t * g x) (markovApply Ω₀ M (fun x => f x + t * g x)) =
          finInner Ω₀ f (markovApply Ω₀ M f) + t * finInner Ω₀ f (markovApply Ω₀ M g) +
          t * finInner Ω₀ g (markovApply Ω₀ M f) + t ^ 2 * finInner Ω₀ g (markovApply Ω₀ M g) := by
        unfold finInner
        have hfun : (fun x => (f x + t * g x) * markovApply Ω₀ M (fun y => f y + t * g y) x) =
            (fun x => f x * markovApply Ω₀ M f x + t * (f x * markovApply Ω₀ M g x) +
              t * (g x * markovApply Ω₀ M f x) + t ^ 2 * (g x * markovApply Ω₀ M g x)) := by
          ext x; rw [markovApply_add, markovApply_smul]; ring
        rw [hfun, finE_add, finE_add, finE_add, finE_smul, finE_smul, finE_smul]
      rw [h1, markovApply_symm hM.symm g f, finInner_comm Ω₀ (markovApply Ω₀ M g) f]
      ring
    linarith
  by_cases hg : finInner Ω₀ g (markovApply Ω₀ M g) = 0
  · rw [hg, mul_zero]
    have h0 : finInner Ω₀ f (markovApply Ω₀ M g) = 0 := by
      by_contra hne
      have h1 := hquad (-(finInner Ω₀ f (markovApply Ω₀ M f) + 1) /
        (2 * finInner Ω₀ f (markovApply Ω₀ M g)))
      rw [hg, mul_zero, add_zero] at h1
      have h2 : 2 * (-(finInner Ω₀ f (markovApply Ω₀ M f) + 1) /
          (2 * finInner Ω₀ f (markovApply Ω₀ M g))) * finInner Ω₀ f (markovApply Ω₀ M g) =
          -(finInner Ω₀ f (markovApply Ω₀ M f) + 1) := by
        field_simp [hne]
      linarith
    simp [h0]
  · have hgpos : 0 < finInner Ω₀ g (markovApply Ω₀ M g) :=
      lt_of_le_of_ne (hM.psd g) (Ne.symm hg)
    have h1 := hquad (-finInner Ω₀ f (markovApply Ω₀ M g) / finInner Ω₀ g (markovApply Ω₀ M g))
    have h2 : finInner Ω₀ f (markovApply Ω₀ M f) +
        2 * (-finInner Ω₀ f (markovApply Ω₀ M g) / finInner Ω₀ g (markovApply Ω₀ M g)) *
          finInner Ω₀ f (markovApply Ω₀ M g) +
        (-finInner Ω₀ f (markovApply Ω₀ M g) / finInner Ω₀ g (markovApply Ω₀ M g)) ^ 2 *
          finInner Ω₀ g (markovApply Ω₀ M g) =
        (finInner Ω₀ f (markovApply Ω₀ M f) * finInner Ω₀ g (markovApply Ω₀ M g) -
          (finInner Ω₀ f (markovApply Ω₀ M g)) ^ 2) / finInner Ω₀ g (markovApply Ω₀ M g) := by
      field_simp [hgpos.ne']
      ring
    rw [h2] at h1
    have h3 : 0 ≤ finInner Ω₀ f (markovApply Ω₀ M f) * finInner Ω₀ g (markovApply Ω₀ M g) -
        (finInner Ω₀ f (markovApply Ω₀ M g)) ^ 2 := by
      have := mul_nonneg h1 hgpos.le
      rwa [div_mul_cancel₀ _ hgpos.ne'] at this
    linarith

omit [DecidableEq α] in
/-- One-step `L²` contraction for a reversible PSD Markov chain on mean-zero functions. -/
lemma finNormSq_markovApply_le {Ω₀ : Finset α} {M : α → α → ℝ} {γ : ℝ}
    (hM : IsRevPSDChain Ω₀ M) (hgap : HasChainGap Ω₀ M γ) (hγ1 : γ ≤ 1)
    {h : α → ℝ} (hh : finE Ω₀ h = 0) :
    finNormSq Ω₀ (markovApply Ω₀ M h) ≤ (1 - γ) ^ 2 * finNormSq Ω₀ h := by
  have hMh_mean : finE Ω₀ (markovApply Ω₀ M h) = 0 := by
    rw [finE_markovApply hM.row_sum hM.symm, hh]
  have hbound : ∀ u : α → ℝ, finE Ω₀ u = 0 →
      finInner Ω₀ u (markovApply Ω₀ M u) ≤ (1 - γ) * finNormSq Ω₀ u := by
    intro u hu
    have h1 := hgap u
    have hvar : finVar Ω₀ u = finNormSq Ω₀ u := by
      unfold finVar
      simp [hu]
    have hsub : finInner Ω₀ u (fun x => u x - markovApply Ω₀ M u x) =
        finNormSq Ω₀ u - finInner Ω₀ u (markovApply Ω₀ M u) := by
      unfold finNormSq finInner
      have : (fun x => u x * (u x - markovApply Ω₀ M u x)) =
          (fun x => u x * u x - u x * markovApply Ω₀ M u x) := by ext x; ring
      rw [this, finE_sub]
    rw [hvar, hsub] at h1
    linarith
  have h1 := hbound h hh
  have h2 := hbound (markovApply Ω₀ M h) hMh_mean
  have hCS := finInner_markovApply_sq_le hM h (markovApply Ω₀ M h)
  have hsymm : finInner Ω₀ h (markovApply Ω₀ M (markovApply Ω₀ M h)) =
      finNormSq Ω₀ (markovApply Ω₀ M h) := by
    unfold finNormSq
    exact markovApply_symm hM.symm h (markovApply Ω₀ M h)
  rw [hsymm] at hCS
  have hprod : (finNormSq Ω₀ (markovApply Ω₀ M h)) ^ 2 ≤
      ((1 - γ) ^ 2 * finNormSq Ω₀ h) * finNormSq Ω₀ (markovApply Ω₀ M h) := by
    calc
      (finNormSq Ω₀ (markovApply Ω₀ M h)) ^ 2
          ≤ finInner Ω₀ h (markovApply Ω₀ M h) *
            finInner Ω₀ (markovApply Ω₀ M h) (markovApply Ω₀ M (markovApply Ω₀ M h)) := hCS
      _ ≤ ((1 - γ) * finNormSq Ω₀ h) * ((1 - γ) * finNormSq Ω₀ (markovApply Ω₀ M h)) :=
            mul_le_mul h1 h2 (hM.psd _) (mul_nonneg (by linarith) (finNormSq_nonneg _ _))
      _ = ((1 - γ) ^ 2 * finNormSq Ω₀ h) * finNormSq Ω₀ (markovApply Ω₀ M h) := by ring
  by_cases h0 : finNormSq Ω₀ (markovApply Ω₀ M h) = 0
  · rw [h0]
    exact mul_nonneg (sq_nonneg _) (finNormSq_nonneg _ _)
  · have hpos : 0 < finNormSq Ω₀ (markovApply Ω₀ M h) :=
      lt_of_le_of_ne (finNormSq_nonneg _ _) (Ne.symm h0)
    nlinarith

lemma markovPow_succ_right (Ω₀ : Finset α) (M : α → α → ℝ) (t : ℕ) :
    ∀ x ∈ Ω₀, ∀ y ∈ Ω₀,
      markovPow Ω₀ M (t + 1) x y = ∑ z ∈ Ω₀, markovPow Ω₀ M t x z * M z y := by
  induction t with
  | zero =>
    intro x hx y hy
    simp [markovPow, hx, hy]
  | succ t ih =>
    intro x hx y hy
    calc
      markovPow Ω₀ M (t + 2) x y
          = ∑ w ∈ Ω₀, M x w * markovPow Ω₀ M (t + 1) w y := rfl
      _ = ∑ w ∈ Ω₀, M x w * ∑ z ∈ Ω₀, markovPow Ω₀ M t w z * M z y := by
            refine Finset.sum_congr rfl fun w hw => by rw [ih w hw y hy]
      _ = ∑ w ∈ Ω₀, ∑ z ∈ Ω₀, (M x w * markovPow Ω₀ M t w z) * M z y := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z ∈ Ω₀, (∑ w ∈ Ω₀, M x w * markovPow Ω₀ M t w z) * M z y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ z ∈ Ω₀, markovPow Ω₀ M (t + 1) x z * M z y := rfl

lemma hasChainGap_le_one {Ω₀ : Finset α} {M : α → α → ℝ} {γ : ℝ}
    (hM : IsRevPSDChain Ω₀ M) (hgap : HasChainGap Ω₀ M γ) (hcard : 2 ≤ Ω₀.card) :
    γ ≤ 1 := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Ω₀.card)
  have hΩ : Ω₀.Nonempty := ⟨x₀, hx₀⟩
  let g : α → ℝ := fun y => if y = x₀ then 1 else 0
  let f : α → ℝ := fun y => g y - finE Ω₀ g
  have hf_mean : finE Ω₀ f = 0 := by
    dsimp only [f]
    rw [finE_sub, finE_const _ hΩ, sub_self]
  have hEg : finE Ω₀ g = 1 / (Ω₀.card : ℝ) := by
    unfold finE
    simp [g, hx₀]
  have hvar_pos : 0 < finVar Ω₀ f := by
    have h1 : finVar Ω₀ f = finNormSq Ω₀ f := by unfold finVar; simp [hf_mean]
    rw [h1]
    unfold finNormSq finInner finE
    refine div_pos ?_ (Nat.cast_pos.mpr (by omega))
    have hterm : 0 < f x₀ * f x₀ := by
      have hfx : f x₀ = 1 - 1 / (Ω₀.card : ℝ) := by simp [f, g, hEg]
      have hcard_gt : (1 : ℝ) < (Ω₀.card : ℝ) := by exact_mod_cast (by omega : 1 < Ω₀.card)
      have hfx_pos : 0 < f x₀ := by
        rw [hfx, sub_pos, div_lt_one (by linarith)]
        exact hcard_gt
      exact mul_pos hfx_pos hfx_pos
    have hle : f x₀ * f x₀ ≤ ∑ x ∈ Ω₀, f x * f x :=
      Finset.single_le_sum (f := fun x => f x * f x) (fun _ _ => mul_self_nonneg _) hx₀
    linarith
  have h1 := hgap f
  have hvar : finVar Ω₀ f = finNormSq Ω₀ f := by unfold finVar; simp [hf_mean]
  have hsub : finInner Ω₀ f (fun x => f x - markovApply Ω₀ M f x) =
      finNormSq Ω₀ f - finInner Ω₀ f (markovApply Ω₀ M f) := by
    unfold finNormSq finInner
    have : (fun x => f x * (f x - markovApply Ω₀ M f x)) =
        (fun x => f x * f x - f x * markovApply Ω₀ M f x) := by ext x; ring
    rw [this, finE_sub]
  have hpsd := hM.psd f
  rw [hvar, hsub] at h1
  rw [hvar] at hvar_pos
  nlinarith

/-- **`L²`-to-`TV` mixing bound** (Step 3 of Theorem A): for any uniform-reversible PSD Markov
chain `M` on `Ω₀` with spectral gap at least `γ`, `‖M^t(x₀, ·) - Unif(Ω₀)‖_TV ≤ (1/2) e^{-γ t} √|Ω₀|`. -/
theorem tvDist_le_of_gap {Ω₀ : Finset α} {M : α → α → ℝ} {γ : ℝ}
    (hM : IsRevPSDChain Ω₀ M) (hgap : HasChainGap Ω₀ M γ)
    {x₀ : α} (hx₀ : x₀ ∈ Ω₀) (t : ℕ) :
    tvDist Ω₀ (fun y => markovPow Ω₀ M t x₀ y) ≤
      (1 / 2 : ℝ) * Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ) := by
  have hΩ_pos : 0 < Ω₀.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  by_cases hcard1 : Ω₀.card = 1
  · have hsing : Ω₀ = {x₀} := Finset.card_eq_one.mp hcard1 |>.elim fun a ha => by
      subst ha
      have : x₀ = a := Finset.mem_singleton.mp hx₀
      subst this; rfl
    subst hsing
    have hpow1 : ∀ s : ℕ, markovPow {x₀} M s x₀ x₀ = 1 := by
      intro s
      induction s with
      | zero => simp [markovPow]
      | succ s ih =>
        have hM1 : M x₀ x₀ = 1 := by
          have := hM.row_sum x₀ hx₀
          simpa using this
        simp [markovPow, hM1, ih]
    have htv0 : tvDist {x₀} (fun y => markovPow {x₀} M t x₀ y) = 0 := by
      unfold tvDist
      simp [hpow1 t]
    rw [htv0]
    positivity
  · have hcard2 : 2 ≤ Ω₀.card := by omega
    have hγ1 : γ ≤ 1 := hasChainGap_le_one hM hgap hcard2
    let h : ℕ → α → ℝ := fun s y => (Ω₀.card : ℝ) * markovPow Ω₀ M s x₀ y - 1
    have hh_step : ∀ s : ℕ, ∀ y ∈ Ω₀, h (s + 1) y = markovApply Ω₀ M (h s) y := by
      intro s y hy
      dsimp only [h]
      unfold markovApply
      rw [markovPow_succ_right Ω₀ M s x₀ hx₀ y hy]
      calc
        (Ω₀.card : ℝ) * (∑ z ∈ Ω₀, markovPow Ω₀ M s x₀ z * M z y) - 1
            = (∑ z ∈ Ω₀, M y z * ((Ω₀.card : ℝ) * markovPow Ω₀ M s x₀ z)) -
              ∑ z ∈ Ω₀, M y z := by
                rw [hM.row_sum y hy, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun z hz => ?_
                rw [hM.symm z hz y hy]
                ring
        _ = ∑ z ∈ Ω₀, M y z * ((Ω₀.card : ℝ) * markovPow Ω₀ M s x₀ z - 1) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun z _ => by ring
    have hh0_mean : finE Ω₀ (h 0) = 0 := by
      unfold finE
      have hsum : ∑ y ∈ Ω₀, h 0 y = 0 := by
        simp [h, markovPow, hx₀]
      rw [hsum, zero_div]
    have hh0_norm : finNormSq Ω₀ (h 0) ≤ (Ω₀.card : ℝ) := by
      unfold finNormSq finInner finE
      have hcardR : (0 : ℝ) < (Ω₀.card : ℝ) := Nat.cast_pos.mpr hΩ_pos
      have hsum : ∑ y ∈ Ω₀, h 0 y * h 0 y = ((Ω₀.card : ℝ) - 1) * (Ω₀.card : ℝ) := by
        have h1 : ∀ y ∈ Ω₀, h 0 y * h 0 y =
            (if x₀ = y then ((Ω₀.card : ℝ) - 1) ^ 2 else 1) := by
          intro y _
          dsimp only [h, markovPow]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1]
        rw [← Finset.sum_filter_add_sum_filter_not Ω₀ (fun y => x₀ = y)]
        have hf1 : Ω₀.filter (fun y => x₀ = y) = {x₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hx₀, h.symm⟩⟩
        have hf2 : (Ω₀.filter (fun y => ¬ x₀ = y)).card = Ω₀.card - 1 := by
          have : Ω₀.filter (fun y => ¬ x₀ = y) = Ω₀.erase x₀ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩
          rw [this, Finset.card_erase_of_mem hx₀]
        rw [hf1, Finset.sum_singleton]
        simp only [↓reduceIte]
        have hsum2 : ∑ y ∈ Ω₀.filter (fun y => ¬ x₀ = y),
            (if x₀ = y then ((Ω₀.card : ℝ) - 1) ^ 2 else (1 : ℝ)) = (Ω₀.card : ℝ) - 1 := by
          have hcongr : ∑ y ∈ Ω₀.filter (fun y => ¬ x₀ = y),
              (if x₀ = y then ((Ω₀.card : ℝ) - 1) ^ 2 else (1 : ℝ)) =
              ∑ _y ∈ Ω₀.filter (fun y => ¬ x₀ = y), (1 : ℝ) :=
            Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hf2, Nat.cast_sub hΩ_pos, Nat.cast_one]
        rw [hsum2]
        ring
      rw [hsum, mul_div_cancel_right₀ _ hcardR.ne']
      linarith
    have hh_ind : ∀ s : ℕ,
        finE Ω₀ (h s) = 0 ∧ finNormSq Ω₀ (h s) ≤ ((1 - γ) ^ s) ^ 2 * finNormSq Ω₀ (h 0) := by
      intro s
      induction s with
      | zero => simp [hh0_mean]
      | succ s ih =>
        have hmean : finE Ω₀ (h (s + 1)) = 0 := by
          rw [finE_congr Ω₀ (hh_step s), finE_markovApply hM.row_sum hM.symm, ih.1]
        refine ⟨hmean, ?_⟩
        have hnorm : finNormSq Ω₀ (h (s + 1)) = finNormSq Ω₀ (markovApply Ω₀ M (h s)) := by
          unfold finNormSq
          exact finInner_congr Ω₀ (hh_step s) (hh_step s)
        rw [hnorm]
        calc
          finNormSq Ω₀ (markovApply Ω₀ M (h s))
              ≤ (1 - γ) ^ 2 * finNormSq Ω₀ (h s) := finNormSq_markovApply_le hM hgap hγ1 ih.1
          _ ≤ (1 - γ) ^ 2 * (((1 - γ) ^ s) ^ 2 * finNormSq Ω₀ (h 0)) :=
                mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
          _ = ((1 - γ) ^ (s + 1)) ^ 2 * finNormSq Ω₀ (h 0) := by ring
    have hexp_le : (1 - γ) ^ t ≤ Real.exp (-γ * (t : ℝ)) := by
      have hbase : 1 - γ ≤ Real.exp (-γ) := by
        have := Real.add_one_le_exp (-γ)
        linarith
      calc
        (1 - γ) ^ t ≤ (Real.exp (-γ)) ^ t := pow_le_pow_left₀ (by linarith) hbase t
        _ = Real.exp ((t : ℝ) * (-γ)) := (Real.exp_nat_mul (-γ) t).symm
        _ = Real.exp (-γ * (t : ℝ)) := by ring_nf
    have hnorm_t : finNormSq Ω₀ (h t) ≤ (Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ)) ^ 2 := by
      have h1 : finNormSq Ω₀ (h t) ≤ ((1 - γ) ^ t) ^ 2 * (Ω₀.card : ℝ) :=
        (hh_ind t).2.trans (mul_le_mul_of_nonneg_left hh0_norm (sq_nonneg _))
      have h2 : ((1 - γ) ^ t) ^ 2 ≤ (Real.exp (-γ * (t : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) t) hexp_le 2
      have h3 : ((1 - γ) ^ t) ^ 2 * (Ω₀.card : ℝ) ≤ (Real.exp (-γ * (t : ℝ))) ^ 2 * (Ω₀.card : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      have hsq : (Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ)) ^ 2 =
          (Real.exp (-γ * (t : ℝ))) ^ 2 * (Ω₀.card : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    have htv_eq : tvDist Ω₀ (fun y => markovPow Ω₀ M t x₀ y) =
        (1 / 2 : ℝ) * finE Ω₀ (fun y => |h t y|) := by
      unfold tvDist finE
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcardR : (0 : ℝ) < (Ω₀.card : ℝ) := Nat.cast_pos.mpr hΩ_pos
      have heq : markovPow Ω₀ M t x₀ y - 1 / (Ω₀.card : ℝ) = h t y / (Ω₀.card : ℝ) := by
        dsimp only [h]
        field_simp [hcardR.ne']
      rw [heq, abs_div, abs_of_pos hcardR]
    have hCS_abs : (finE Ω₀ (fun y => |h t y|)) ^ 2 ≤ finNormSq Ω₀ (h t) := by
      have h1 := finE_sq_le Ω₀ ⟨x₀, hx₀⟩ (fun y => |h t y|)
      have h2 : finNormSq Ω₀ (fun y => |h t y|) = finNormSq Ω₀ (h t) := by
        unfold finNormSq finInner
        exact finE_congr Ω₀ fun y _ => by simp [abs_mul_abs_self]
      rwa [h2] at h1
    have hL1 : finE Ω₀ (fun y => |h t y|) ≤
        Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ) := by
      have hsq : (finE Ω₀ (fun y => |h t y|)) ^ 2 ≤
          (Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ)) ^ 2 :=
        hCS_abs.trans hnorm_t
      have hnn1 : 0 ≤ finE Ω₀ (fun y => |h t y|) := finE_nonneg Ω₀ fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ Real.exp (-γ * (t : ℝ)) * Real.sqrt (Ω₀.card : ℝ) := by positivity
      nlinarith
    rw [htv_eq]
    linarith

/-- General mixing-time deduction from `IsRevPSDChain` and `HasChainGap` on `Ω G L`. -/
lemma mixing_of_chain_gap_list {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {M : (V → C) → (V → C) → ℝ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hM : IsRevPSDChain (Ω G L) M) (hgap : HasChainGap (Ω G L) M γ)
    {σ₀ : V → C} (hσ₀ : σ₀ ∈ Ω G L) {t : ℕ}
    (ht : (1 / γ) * ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) +
        Real.log (1 / (2 * ε))) ≤ (t : ℝ)) :
    tvDist (Ω G L) (fun y => markovPow (Ω G L) M t σ₀ y) ≤ ε := by
  have hLv_pos : ∀ v : V, (0 : ℝ) < ((L v).card : ℝ) := by
    intro v
    have hv : σ₀ v ∈ L v := ((mem_Ω_iff G L σ₀).mp hσ₀).1 v
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ₀ v, hv⟩)
  let P : ℝ := ∏ v : V, ((L v).card : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun v _ => hLv_pos v
  have hcard_le : ((Ω G L).card : ℝ) ≤ P := by
    have hnat : (Ω G L).card ≤ ∏ v : V, (L v).card := by
      calc
        (Ω G L).card ≤ (Fintype.piFinset L).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∏ v : V, (L v).card := Fintype.card_piFinset L
    simpa [P] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hlogP : ∑ v : V, Real.log ((L v).card : ℝ) = Real.log P :=
    (Real.log_prod fun v _ => (hLv_pos v).ne').symm
  have hγt : (1 / 2 : ℝ) * Real.log P + Real.log (1 / (2 * ε)) ≤ γ * (t : ℝ) := by
    rw [← hlogP]
    have h1 := mul_le_mul_of_nonneg_left ht hγ.le
    have h2 : γ * (1 / γ) = 1 := by field_simp [hγ.ne']
    linarith [show γ * ((1 / γ) * ((1 / 2 : ℝ) * ∑ v : V, Real.log ((L v).card : ℝ) +
        Real.log (1 / (2 * ε)))) =
        (1 / 2 : ℝ) * ∑ v : V, Real.log ((L v).card : ℝ) + Real.log (1 / (2 * ε)) by
      rw [← mul_assoc, h2, one_mul]]
  have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log P) = Real.sqrt P := by
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log P)) ^ 2 = (Real.sqrt P) ^ 2 := by
      rw [Real.sq_sqrt hP_pos.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log P) = Real.log P := by push_cast; ring
      rw [this, Real.exp_log hP_pos]
    have hnn1 : 0 ≤ Real.exp ((1 / 2 : ℝ) * Real.log P) := (Real.exp_pos _).le
    have hnn2 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
    nlinarith
  have hbound : Real.exp (-γ * (t : ℝ)) * Real.sqrt P ≤ 2 * ε := by
    rw [← hexp_sqrt, ← Real.exp_add]
    have hle : -γ * (t : ℝ) + (1 / 2 : ℝ) * Real.log P ≤ -Real.log (1 / (2 * ε)) := by linarith
    calc
      Real.exp (-γ * (t : ℝ) + (1 / 2 : ℝ) * Real.log P)
          ≤ Real.exp (-Real.log (1 / (2 * ε))) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (Real.log (1 / (2 * ε))))⁻¹ := Real.exp_neg _
      _ = (1 / (2 * ε))⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = 2 * ε := by field_simp [hε.ne']
  calc
    tvDist (Ω G L) (fun y => markovPow (Ω G L) M t σ₀ y)
        ≤ (1 / 2 : ℝ) * Real.exp (-γ * (t : ℝ)) * Real.sqrt ((Ω G L).card : ℝ) :=
          tvDist_le_of_gap hM hgap hσ₀ t
    _ ≤ (1 / 2 : ℝ) * Real.exp (-γ * (t : ℝ)) * Real.sqrt P := by
          gcongr
    _ = (1 / 2 : ℝ) * (Real.exp (-γ * (t : ℝ)) * Real.sqrt P) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 * ε) := by linarith
    _ = ε := by ring

end ReversibleMarkov

/-! ### Heat-Bath Glauber Dynamics Kernel, Gap, and Mixing -/

section HeatBathChain

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Single-site heat-bath transition kernel `P_v(σ, τ)`. -/
noncomputable def siteHeatBathKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (v : V) (σ τ : V → C) : ℝ :=
  if τ v ∈ avail G L σ v ∧ recolor σ v (τ v) = τ then pInv G L σ v else 0

/-- Discrete-time single-site heat-bath Glauber kernel `P(σ, τ) = (1/n) ∑_v P_v(σ, τ)`. -/
noncomputable def heatBathKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (σ τ : V → C) : ℝ :=
  (∑ v : V, siteHeatBathKernel G L v σ τ) / (Fintype.card V : ℝ)

lemma markovApply_siteHeatBathKernel {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (v : V) (f : (V → C) → ℝ) {σ : V → C} (hσ : σ ∈ Ω G L) :
    markovApply (Ω G L) (siteHeatBathKernel G L v) f σ = Pv G L v f σ := by
  unfold markovApply siteHeatBathKernel Pv pInv
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun τ => τ v ∈ avail G L σ v ∧ recolor σ v (τ v) = τ)]
  have hbij :
      ∑ τ ∈ (Ω G L).filter (fun τ => τ v ∈ avail G L σ v ∧ recolor σ v (τ v) = τ),
        (1 / (availCard G L σ v : ℝ)) * f τ =
      ∑ c ∈ avail G L σ v, (1 / (availCard G L σ v : ℝ)) * f (recolor σ v c) := by
    symm
    refine Finset.sum_bij (fun c _ => recolor σ v c) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter]
      refine ⟨recolor_mem_Ω hσ hc, ?_, ?_⟩
      · simpa [recolor] using hc
      · simp [recolor]
    · intro c₁ _ c₂ _ hEq
      have := congrFun hEq v
      simpa [recolor] using this
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      exact ⟨τ v, hτ.2.1, hτ.2.2⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.mul_sum, one_div_mul_eq_div]

lemma markovApply_heatBathKernel {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (f : (V → C) → ℝ) {σ : V → C} (hσ : σ ∈ Ω G L) :
    markovApply (Ω G L) (heatBathKernel G L) f σ = PheatBath G L f σ := by
  unfold markovApply heatBathKernel PheatBath
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun v _ => markovApply_siteHeatBathKernel v f hσ

lemma siteHeatBathKernel_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} (v : V) {σ τ : V → C} (hσ : σ ∈ Ω G L) (hτ : τ ∈ Ω G L) :
    siteHeatBathKernel G L v σ τ = siteHeatBathKernel G L v τ σ := by
  unfold siteHeatBathKernel
  have hiff :
      (τ v ∈ avail G L σ v ∧ recolor σ v (τ v) = τ) ↔
      (σ v ∈ avail G L τ v ∧ recolor τ v (σ v) = σ) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hav : avail G L τ v = avail G L σ v := by rw [← h2, avail_recolor_same]
      refine ⟨hav ▸ self_mem_avail hσ v, ?_⟩
      rw [← h2]
      ext w
      by_cases hw : w = v <;> simp [recolor, hw]
    · rintro ⟨h1, h2⟩
      have hav : avail G L σ v = avail G L τ v := by rw [← h2, avail_recolor_same]
      refine ⟨hav ▸ self_mem_avail hτ v, ?_⟩
      rw [← h2]
      ext w
      by_cases hw : w = v <;> simp [recolor, hw]
  split_ifs with h1 h2 h2
  · have hav : avail G L τ v = avail G L σ v := by rw [← h1.2, avail_recolor_same]
    unfold pInv availCard
    rw [hav]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

/-- The heat-bath Glauber chain on `Ω(G, L)` is uniform-reversible and positive semidefinite. -/
theorem heatBath_isRevPSD {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [Nonempty V] :
    IsRevPSDChain (Ω G L) (heatBathKernel G L) where
  nonneg := by
    intro σ _ τ _
    unfold heatBathKernel siteHeatBathKernel pInv
    refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
    split_ifs <;> positivity
  row_sum := by
    intro σ hσ
    have h1 := markovApply_heatBathKernel (G := G) (L := L) (fun _ => 1) hσ
    have h2 : markovApply (Ω G L) (heatBathKernel G L) (fun _ => 1) σ =
        ∑ τ ∈ Ω G L, heatBathKernel G L σ τ := by
      unfold markovApply; simp
    rw [← h2, h1]
    unfold PheatBath
    have hcongr : ∑ v : V, Pv G L v (fun _ => 1) σ = ∑ _v : V, (1 : ℝ) :=
      Finset.sum_congr rfl fun v _ => Pv_const hσ v 1
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  symm := by
    intro σ hσ τ hτ
    unfold heatBathKernel
    congr 1
    exact Finset.sum_congr rfl fun v _ => siteHeatBathKernel_symm v hσ hτ
  psd := by
    intro f
    have h1 : finInner (Ω G L) f (markovApply (Ω G L) (heatBathKernel G L) f) =
        finInner (Ω G L) f (PheatBath G L f) :=
      finInner_congr (Ω G L) (fun _ _ => rfl) fun σ hσ => markovApply_heatBathKernel f hσ
    rw [h1]
    have h2 : finInner (Ω G L) f (PheatBath G L f) =
        (∑ v : V, finNormSq (Ω G L) (Pv G L v f)) / (Fintype.card V : ℝ) := by
      unfold finInner PheatBath finE
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm, div_right_comm]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      change finInner (Ω G L) f (Pv G L v f) = finNormSq (Ω G L) (Pv G L v f)
      have hidem : finInner (Ω G L) f (Pv G L v f) =
          finInner (Ω G L) f (Pv G L v (Pv G L v f)) :=
        finInner_congr (Ω G L) (fun _ _ => rfl) fun σ hσ => (Pv_idem hσ v f).symm
      rw [hidem, finInner_Pv_selfAdj]
      rfl
    rw [h2]
    exact div_nonneg (Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _) (Nat.cast_nonneg _)

/-- Discrete-time heat-bath Glauber spectral gap `gap(P) ≥ κ / |V|` from unit-rate gap `κ`. -/
theorem heatBath_gap {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [Nonempty V] {κ : ℝ} (hgap : HasUnitRateGap G L κ) :
    HasChainGap (Ω G L) (heatBathKernel G L) (κ / (Fintype.card V : ℝ)) := by
  intro f
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : ∀ σ ∈ Ω G L,
      f σ - markovApply (Ω G L) (heatBathKernel G L) f σ =
        Lop G L f σ / (Fintype.card V : ℝ) := by
    intro σ hσ
    rw [markovApply_heatBathKernel f hσ]
    unfold PheatBath Lop Qv
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hn.ne']
  have hinner :
      finInner (Ω G L) f (fun σ => f σ - markovApply (Ω G L) (heatBathKernel G L) f σ) =
        finInner (Ω G L) f (Lop G L f) / (Fintype.card V : ℝ) := by
    rw [finInner_congr (Ω G L) (fun _ _ => rfl) hdiff]
    unfold finInner finE
    simp_rw [mul_div_assoc', ← Finset.sum_div, div_right_comm]
  rw [hinner, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hgap f) hn.le

/-- **Part (1) of Theorem A**: heat-bath Glauber dynamics is reversible PSD, has spectral gap at
least `κ / |V|`, and mixes in total variation within `ε` after
`⌈(|V| / κ) ((1/2) ∑_v ln |L_v| + ln(1/(2ε)))⌉` steps. -/
theorem heatBath_chain_gap_and_mixing {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} [Nonempty V] {κ : ℝ} (hκ : 0 < κ) (hgap : HasUnitRateGap G L κ) :
    IsRevPSDChain (Ω G L) (heatBathKernel G L) ∧
    HasChainGap (Ω G L) (heatBathKernel G L) (κ / (Fintype.card V : ℝ)) ∧
    ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / (2 * ε))) ≤ (t : ℝ) →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε := by
  have hPSD := heatBath_isRevPSD (G := G) (L := L)
  have hCG := heatBath_gap hgap
  refine ⟨hPSD, hCG, ?_⟩
  intro ε hε0 _ σ₀ hσ₀ t ht
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mixing_of_chain_gap_list (div_pos hκ hn) hε0 hPSD hCG hσ₀ ?_
  simpa [one_div_div] using ht

end HeatBathChain

/-! ### Section 3: Metropolis and Lazy Vigoda Flip Dynamics on `Ω(G, q)` -/

section MetropolisAndVigoda

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform list assignment `L_v = {0, ..., q - 1}` for proper `q`-colorings. -/
def unifList (q : ℕ) : V → Finset ℕ := fun _ => Finset.range q

/-- Single proposed Metropolis move at vertex `v` with color `c`. -/
def metropolisStep (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ : V → ℕ) (v : V) (c : ℕ) : V → ℕ :=
  if c ∈ avail G (unifList q) σ v then recolor σ v c else σ

/-- Single-site Metropolis transition kernel `P_{Met, v}(σ, τ)`. -/
noncomputable def siteMetropolisKernel (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (v : V) (σ τ : V → ℕ) : ℝ :=
  (((Finset.range q).filter (fun c => metropolisStep G q σ v c = τ)).card : ℝ) / (q : ℝ)

/-- Discrete-time Metropolis chain kernel `P_{Met}(σ, τ) = (1/n) ∑_v P_{Met, v}(σ, τ)`. -/
noncomputable def metropolisKernel (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ τ : V → ℕ) : ℝ :=
  (∑ v : V, siteMetropolisKernel G q v σ τ) / (Fintype.card V : ℝ)

lemma metropolisStep_mem_Ω {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (v : V) (c : ℕ) :
    metropolisStep G q σ v c ∈ Ω G (unifList q) := by
  unfold metropolisStep
  split_ifs with hc
  · exact recolor_mem_Ω hσ hc
  · exact hσ

omit [DecidableEq V] in
lemma avail_subset_range (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ : V → ℕ) (v : V) :
    avail G (unifList q) σ v ⊆ Finset.range q :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
lemma availCard_le_q (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ : V → ℕ) (v : V) :
    availCard G (unifList q) σ v ≤ q := by
  calc
    availCard G (unifList q) σ v ≤ (Finset.range q).card :=
      Finset.card_le_card (avail_subset_range G q σ v)
    _ = q := Finset.card_range q

lemma markovApply_siteMetropolisKernel {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hq : 0 < q) (v : V) (f : (V → ℕ) → ℝ) {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) :
    markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f σ =
      (1 - (availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * f σ +
        ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Pv G (unifList q) v f σ := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hfib :
      ∑ τ ∈ Ω G (unifList q),
        (((Finset.range q).filter (fun c => metropolisStep G q σ v c = τ)).card : ℝ) * f τ =
      ∑ c ∈ Finset.range q, f (metropolisStep G q σ v c) := by
    have h1 :
        ∑ τ ∈ Ω G (unifList q),
          ∑ c ∈ (Finset.range q).filter (fun c => metropolisStep G q σ v c = τ),
            f (metropolisStep G q σ v c) =
        ∑ c ∈ Finset.range q, f (metropolisStep G q σ v c) :=
      Finset.sum_fiberwise_of_maps_to (fun c _ => metropolisStep_mem_Ω hσ v c) _
    rw [← h1]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcongr :
        ∑ c ∈ (Finset.range q).filter (fun c => metropolisStep G q σ v c = τ),
          f (metropolisStep G q σ v c) =
        ∑ _c ∈ (Finset.range q).filter (fun c => metropolisStep G q σ v c = τ), f τ :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsplit :
      ∑ c ∈ Finset.range q, f (metropolisStep G q σ v c) =
        ((q : ℝ) - (availCard G (unifList q) σ v : ℝ)) * f σ +
          ∑ c ∈ avail G (unifList q) σ v, f (recolor σ v c) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q)
      (fun c => c ∈ avail G (unifList q) σ v)]
    have hf1 : (Finset.range q).filter (fun c => c ∈ avail G (unifList q) σ v) =
        avail G (unifList q) σ v := by
      ext c
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hc => avail_subset_range G q σ v hc
    have hsum1 :
        ∑ c ∈ (Finset.range q).filter (fun c => c ∈ avail G (unifList q) σ v),
          f (metropolisStep G q σ v c) =
        ∑ c ∈ avail G (unifList q) σ v, f (recolor σ v c) := by
      rw [hf1]
      exact Finset.sum_congr rfl fun c hc => by simp [metropolisStep, hc]
    have hsum2 :
        ∑ c ∈ (Finset.range q).filter (fun c => c ∉ avail G (unifList q) σ v),
          f (metropolisStep G q σ v c) =
        ((q : ℝ) - (availCard G (unifList q) σ v : ℝ)) * f σ := by
      have hcongr :
          ∑ c ∈ (Finset.range q).filter (fun c => c ∉ avail G (unifList q) σ v),
            f (metropolisStep G q σ v c) =
          ∑ _c ∈ (Finset.range q).filter (fun c => c ∉ avail G (unifList q) σ v), f σ :=
        Finset.sum_congr rfl fun c hc => by simp [metropolisStep, (Finset.mem_filter.mp hc).2]
      have hcard :
          ((Finset.range q).filter (fun c => c ∉ avail G (unifList q) σ v)).card =
            q - availCard G (unifList q) σ v := by
        have hsub : (Finset.range q).filter (fun c => c ∉ avail G (unifList q) σ v) =
            Finset.range q \ avail G (unifList q) σ v := by
          ext c; simp
        rw [hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr (avail_subset_range G q σ v),
          Finset.card_range]
        rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (availCard_le_q G q σ v)]
    rw [hsum1, hsum2, add_comm]
  unfold markovApply siteMetropolisKernel
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hfib, hsplit, add_div]
  unfold Pv
  have ha_pos : (availCard G (unifList q) σ v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  field_simp [hqR.ne', ha_pos]

lemma siteMetropolisKernel_offDiag {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (v : V) {σ τ : V → ℕ} (hne : σ ≠ τ) :
    siteMetropolisKernel G q v σ τ =
      if τ v ∈ avail G (unifList q) σ v ∧ recolor σ v (τ v) = τ then 1 / (q : ℝ) else 0 := by
  unfold siteMetropolisKernel
  split_ifs with h
  · have hfilt : (Finset.range q).filter (fun c => metropolisStep G q σ v c = τ) = {τ v} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hc⟩
        unfold metropolisStep at hc
        split_ifs at hc with hav
        · have := congrFun hc v
          simpa [recolor] using this
        · exact (hne hc).elim
      · rintro rfl
        refine ⟨avail_subset_range G q σ v h.1, ?_⟩
        simp [metropolisStep, h.1, h.2]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.range q).filter (fun c => metropolisStep G q σ v c = τ) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hc
      unfold metropolisStep at hc
      split_ifs at hc with hav
      · have hcv : c = τ v := by
          have := congrFun hc v
          simpa [recolor] using this
        subst hcv
        exact h ⟨hav, hc⟩
      · exact hne hc
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

lemma siteMetropolisKernel_symm {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (v : V) {σ τ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (hτ : τ ∈ Ω G (unifList q)) :
    siteMetropolisKernel G q v σ τ = siteMetropolisKernel G q v τ σ := by
  by_cases hEq : σ = τ
  · subst hEq; rfl
  · rw [siteMetropolisKernel_offDiag v hEq, siteMetropolisKernel_offDiag v (Ne.symm hEq)]
    have hiff :
        (τ v ∈ avail G (unifList q) σ v ∧ recolor σ v (τ v) = τ) ↔
        (σ v ∈ avail G (unifList q) τ v ∧ recolor τ v (σ v) = σ) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hav : avail G (unifList q) τ v = avail G (unifList q) σ v := by
          rw [← h2, avail_recolor_same]
        refine ⟨hav ▸ self_mem_avail hσ v, ?_⟩
        rw [← h2]
        ext w; by_cases hw : w = v <;> simp [recolor, hw]
      · rintro ⟨h1, h2⟩
        have hav : avail G (unifList q) σ v = avail G (unifList q) τ v := by
          rw [← h2, avail_recolor_same]
        refine ⟨hav ▸ self_mem_avail hτ v, ?_⟩
        rw [← h2]
        ext w; by_cases hw : w = v <;> simp [recolor, hw]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl

lemma Pv_mul_avail_factor {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [DecidableEq C] (v : V) (φ : ℕ → ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Pv G L v (fun τ => φ (availCard G L τ v) * f τ) σ =
      φ (availCard G L σ v) * Pv G L v f σ := by
  unfold Pv
  have hcongr :
      ∑ c ∈ avail G L σ v, φ (availCard G L (recolor σ v c) v) * f (recolor σ v c) =
      ∑ c ∈ avail G L σ v, φ (availCard G L σ v) * f (recolor σ v c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold availCard
    rw [avail_recolor_same]
  rw [hcongr, ← Finset.mul_sum, mul_div_assoc]

lemma Qv_mul_avail_factor {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [DecidableEq C] (v : V) (φ : ℕ → ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Qv G L v (fun τ => φ (availCard G L τ v) * f τ) σ =
      φ (availCard G L σ v) * Qv G L v f σ := by
  unfold Qv
  rw [Pv_mul_avail_factor]
  ring

/-- The Metropolis chain on `Ω(G, q)` is uniform-reversible and positive semidefinite. -/
theorem metropolis_isRevPSD {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    [Nonempty V] (hq : 0 < q) :
    IsRevPSDChain (Ω G (unifList q)) (metropolisKernel G q) where
  nonneg := by
    intro σ _ τ _
    unfold metropolisKernel siteMetropolisKernel
    refine div_nonneg (Finset.sum_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  row_sum := by
    intro σ hσ
    have h1 : ∑ τ ∈ Ω G (unifList q), metropolisKernel G q σ τ =
        (∑ v : V, markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) (fun _ => 1) σ) /
          (Fintype.card V : ℝ) := by
      unfold metropolisKernel markovApply
      rw [← Finset.sum_div, Finset.sum_comm]
      simp
    rw [h1]
    have hcongr :
        ∑ v : V, markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) (fun _ => 1) σ =
        ∑ _v : V, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [markovApply_siteMetropolisKernel hq v _ hσ, Pv_const hσ]
      ring
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  symm := by
    intro σ hσ τ hτ
    unfold metropolisKernel
    congr 1
    exact Finset.sum_congr rfl fun v _ => siteMetropolisKernel_symm v hσ hτ
  psd := by
    intro f
    have happ : ∀ σ ∈ Ω G (unifList q),
        markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ =
          (∑ v : V, markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f σ) /
            (Fintype.card V : ℝ) := by
      intro σ _
      unfold markovApply metropolisKernel
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [finInner_congr _ (fun _ _ => rfl) happ]
    have hsum :
        finInner (Ω G (unifList q)) f
          (fun σ => (∑ v : V, markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f σ) /
            (Fintype.card V : ℝ)) =
        (∑ v : V, finInner (Ω G (unifList q)) f
          (markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f)) / (Fintype.card V : ℝ) := by
      unfold finInner finE
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm, div_right_comm, Finset.sum_div]
    rw [hsum]
    refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
    have hv_eq :
        finInner (Ω G (unifList q)) f
          (markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f) =
        finE (Ω G (unifList q))
          (fun σ => (1 - (availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * (f σ) ^ 2) +
        finNormSq (Ω G (unifList q))
          (Pv G (unifList q) v (fun τ => Real.sqrt ((availCard G (unifList q) τ v : ℝ) / (q : ℝ)) * f τ)) := by
      have hstep :
          finInner (Ω G (unifList q)) f
            (markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f) =
          finE (Ω G (unifList q))
            (fun σ => (1 - (availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * (f σ) ^ 2) +
          finE (Ω G (unifList q))
            (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * (f σ * Pv G (unifList q) v f σ)) := by
        rw [← finE_add]
        unfold finInner
        refine finE_congr _ fun σ hσ => ?_
        rw [markovApply_siteMetropolisKernel hq v f hσ]
        ring
      rw [hstep]
      congr 1
      let g : (V → ℕ) → ℝ := fun τ =>
        Real.sqrt ((availCard G (unifList q) τ v : ℝ) / (q : ℝ)) * f τ
      have h1 :
          finE (Ω G (unifList q))
            (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * (f σ * Pv G (unifList q) v f σ)) =
          finInner (Ω G (unifList q)) g (Pv G (unifList q) v g) := by
        unfold finInner
        refine finE_congr _ fun σ _ => ?_
        have hPvg : Pv G (unifList q) v g σ =
            Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Pv G (unifList q) v f σ :=
          Pv_mul_avail_factor v (fun k => Real.sqrt ((k : ℝ) / (q : ℝ))) f σ
        rw [hPvg]
        have hsq : Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
            Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) =
            (availCard G (unifList q) σ v : ℝ) / (q : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        dsimp only [g]
        calc
          (availCard G (unifList q) σ v : ℝ) / (q : ℝ) * (f σ * Pv G (unifList q) v f σ)
              = (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
                  Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ))) *
                  (f σ * Pv G (unifList q) v f σ) := by rw [hsq]
          _ = Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * f σ *
                (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
                  Pv G (unifList q) v f σ) := by ring
      rw [h1]
      have hidem : finInner (Ω G (unifList q)) g (Pv G (unifList q) v g) =
          finInner (Ω G (unifList q)) g (Pv G (unifList q) v (Pv G (unifList q) v g)) :=
        finInner_congr _ (fun _ _ => rfl) fun σ hσ => (Pv_idem hσ v g).symm
      rw [hidem, finInner_Pv_selfAdj]
      rfl
    rw [hv_eq]
    refine add_nonneg (finE_nonneg _ fun σ _ => mul_nonneg ?_ (sq_nonneg _)) (finNormSq_nonneg _ _)
    have hle : (availCard G (unifList q) σ v : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (availCard_le_q G q σ v)
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [sub_nonneg, div_le_one hqR]
    exact hle

/-- **Metropolis spectral gap** (Step 4 of Theorem A): when `q ≥ (5/4)Δ`,
`gap(P_{Met}) ≥ κ / (5 |V|)`. -/
theorem metropolis_gap {G : SimpleGraph V} [DecidableRel G.Adj] {Δ q : ℕ} {κ : ℝ}
    [Nonempty V] (hΔ : 0 < Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hq : (5 : ℝ) / 4 * (Δ : ℝ) ≤ (q : ℝ))
    (hgap : HasUnitRateGap G (unifList q) κ) :
    HasChainGap (Ω G (unifList q)) (metropolisKernel G q)
      (κ / (5 * (Fintype.card V : ℝ))) := by
  have hq_pos : 0 < q := by
    have h1 : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have h2 : (0 : ℝ) < (q : ℝ) := by linarith
    exact Nat.cast_pos.mp h2
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro f
  have hdir_eq :
      finInner (Ω G (unifList q)) f
        (fun σ => f σ - markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ) =
      (∑ v : V, finE (Ω G (unifList q))
        (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
          (Qv G (unifList q) v f σ) ^ 2)) / (Fintype.card V : ℝ) := by
    have hdiff : ∀ σ ∈ Ω G (unifList q),
        f σ - markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ =
          (∑ v : V, ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ) /
            (Fintype.card V : ℝ) := by
      intro σ hσ
      have happ : markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ =
          (∑ v : V, markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f σ) /
            (Fintype.card V : ℝ) := by
        unfold markovApply metropolisKernel
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [happ]
      have hsub : ∑ v : V, (f σ - markovApply (Ω G (unifList q)) (siteMetropolisKernel G q v) f σ) =
          ∑ v : V, ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [markovApply_siteMetropolisKernel hq_pos v f hσ]
        unfold Qv
        ring
      rw [← hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hn.ne']
    rw [finInner_congr _ (fun _ _ => rfl) hdiff]
    have h1 :
        finInner (Ω G (unifList q)) f
          (fun σ => (∑ v : V, ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
            Qv G (unifList q) v f σ) / (Fintype.card V : ℝ)) =
        (∑ v : V, finInner (Ω G (unifList q)) f
          (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
            Qv G (unifList q) v f σ)) / (Fintype.card V : ℝ) := by
      unfold finInner finE
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm, div_right_comm, Finset.sum_div]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    let g : (V → ℕ) → ℝ := fun τ =>
      Real.sqrt ((availCard G (unifList q) τ v : ℝ) / (q : ℝ)) * f τ
    have h2 :
        finInner (Ω G (unifList q)) f
          (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ) =
        finInner (Ω G (unifList q)) g (Qv G (unifList q) v g) := by
      unfold finInner
      refine finE_congr _ fun σ _ => ?_
      have hQvg : Qv G (unifList q) v g σ =
          Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ :=
        Qv_mul_avail_factor v (fun k => Real.sqrt ((k : ℝ) / (q : ℝ))) f σ
      rw [hQvg]
      have hsq : Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
          Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) =
          (availCard G (unifList q) σ v : ℝ) / (q : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      dsimp only [g]
      calc
        f σ * ((availCard G (unifList q) σ v : ℝ) / (q : ℝ) * Qv G (unifList q) v f σ)
            = (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
                Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ))) *
                (f σ * Qv G (unifList q) v f σ) := by rw [hsq]; ring
        _ = Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * f σ *
              (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
                Qv G (unifList q) v f σ) := by ring
    rw [h2, finInner_Qv_eq_normSq]
    unfold finNormSq finInner
    refine finE_congr _ fun σ _ => ?_
    have hQvg : Qv G (unifList q) v g σ =
        Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ :=
      Qv_mul_avail_factor v (fun k => Real.sqrt ((k : ℝ) / (q : ℝ))) f σ
    rw [hQvg]
    have hsq : Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
        Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) =
        (availCard G (unifList q) σ v : ℝ) / (q : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc
      (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ) *
          (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) * Qv G (unifList q) v f σ)
          = (Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
              Real.sqrt ((availCard G (unifList q) σ v : ℝ) / (q : ℝ))) *
              (Qv G (unifList q) v f σ) ^ 2 := by ring
      _ = (availCard G (unifList q) σ v : ℝ) / (q : ℝ) * (Qv G (unifList q) v f σ) ^ 2 := by
            rw [hsq]
  rw [hdir_eq]
  have hfrac : ∀ v : V, ∀ σ : V → ℕ,
      (1 / 5 : ℝ) ≤ (availCard G (unifList q) σ v : ℝ) / (q : ℝ) := by
    intro v σ
    have hdeg_le : G.degree v ≤ q := by
      have h1 : (G.degree v : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg v)
      have h2 : (G.degree v : ℝ) ≤ (q : ℝ) := by linarith
      exact Nat.cast_le.mp h2
    have hav : q - G.degree v ≤ availCard G (unifList q) σ v := by
      simpa [unifList, Finset.card_range] using availCard_ge_sub_degree G (unifList q) σ v
    have havR : (q : ℝ) - (Δ : ℝ) ≤ (availCard G (unifList q) σ v : ℝ) := by
      have h1 : ((q - G.degree v : ℕ) : ℝ) ≤ (availCard G (unifList q) σ v : ℝ) :=
        Nat.cast_le.mpr hav
      rw [Nat.cast_sub hdeg_le] at h1
      have h2 : (G.degree v : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg v)
      linarith
    rw [div_le_div_iff₀ (by norm_num) hqR]
    linarith
  have hsum_ge :
      (1 / 5 : ℝ) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        ∑ v : V, finE (Ω G (unifList q))
          (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
            (Qv G (unifList q) v f σ) ^ 2) := by
    rw [finInner_Lop_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : (1 / 5 : ℝ) * finNormSq (Ω G (unifList q)) (Qv G (unifList q) v f) =
        finE (Ω G (unifList q)) (fun σ => (1 / 5 : ℝ) * (Qv G (unifList q) v f σ) ^ 2) := by
      unfold finNormSq finInner
      rw [← finE_smul]
      exact finE_congr _ fun σ _ => by ring
    rw [h1]
    exact finE_mono _ fun σ _ => mul_le_mul_of_nonneg_right (hfrac v σ) (sq_nonneg _)
  have hgap_f := hgap f
  calc
    κ / (5 * (Fintype.card V : ℝ)) * finVar (Ω G (unifList q)) f
        = ((1 / 5 : ℝ) * (κ * finVar (Ω G (unifList q)) f)) / (Fintype.card V : ℝ) := by ring
    _ ≤ ((1 / 5 : ℝ) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) /
          (Fintype.card V : ℝ) := by
          gcongr
    _ ≤ (∑ v : V, finE (Ω G (unifList q))
          (fun σ => ((availCard G (unifList q) σ v : ℝ) / (q : ℝ)) *
            (Qv G (unifList q) v f σ) ^ 2)) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right hsum_ge hn.le

/-! #### Kempe Clusters and Lazy Vigoda Flip Dynamics -/

/-- The `{a, b}`-bicolored subgraph of `G` under coloring `σ`. -/
def kempeGraph {C : Type*} (G : SimpleGraph V) (σ : V → C) (a b : C) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ (σ u = a ∨ σ u = b) ∧ (σ w = a ∨ σ w = b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- The maximal `{σ v, c}`-Kempe cluster containing `v`. -/
noncomputable def kempeCluster {C : Type*} (G : SimpleGraph V) (σ : V → C)
    (v : V) (c : C) : Finset V :=
  @Finset.filter V (fun w => (kempeGraph G σ (σ v) c).Reachable v w)
    (Classical.decPred _) Finset.univ

/-- Swapping colors `σ v` and `c` on `kempeCluster G σ v c`. -/
noncomputable def kempeFlip {C : Type*} [DecidableEq C] (G : SimpleGraph V)
    (σ : V → C) (v : V) (c : C) (w : V) : C :=
  if w ∈ kempeCluster G σ v c then
    if σ w = σ v then c else σ v
  else σ w

omit [DecidableEq V] in
lemma mem_kempeCluster_iff {C : Type*} (G : SimpleGraph V) (σ : V → C) (v : V) (c : C) (w : V) :
    w ∈ kempeCluster G σ v c ↔ (kempeGraph G σ (σ v) c).Reachable v w := by
  simp [kempeCluster]

omit [DecidableEq V] in
lemma self_mem_kempeCluster {C : Type*} (G : SimpleGraph V) (σ : V → C) (v : V) (c : C) :
    v ∈ kempeCluster G σ v c :=
  (mem_kempeCluster_iff G σ v c v).mpr (SimpleGraph.Reachable.refl v)

omit [DecidableEq V] in
lemma kempeCluster_card_pos {C : Type*} (G : SimpleGraph V) (σ : V → C) (v : V) (c : C) :
    0 < (kempeCluster G σ v c).card :=
  Finset.card_pos.mpr ⟨v, self_mem_kempeCluster G σ v c⟩

omit [DecidableEq V] in
lemma kempeCluster_color {C : Type*} (G : SimpleGraph V) (σ : V → C) (v : V) (c : C)
    {w : V} (hw : w ∈ kempeCluster G σ v c) :
    σ w = σ v ∨ σ w = c := by
  rw [mem_kempeCluster_iff] at hw
  obtain ⟨p⟩ := hw
  have hwalk : ∀ {u w : V}, (kempeGraph G σ (σ v) c).Walk u w →
      (σ u = σ v ∨ σ u = c) → (σ w = σ v ∨ σ w = c) := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun _ => ih hxy.2.2
  exact hwalk p (Or.inl rfl)

omit [DecidableEq V] in
lemma kempeCluster_boundary {C : Type*} (G : SimpleGraph V) (σ : V → C) (v : V) (c : C)
    {u w : V} (hu : u ∈ kempeCluster G σ v c) (hw : w ∉ kempeCluster G σ v c)
    (hadj : G.Adj u w) :
    σ w ≠ σ v ∧ σ w ≠ c := by
  have hu_col := kempeCluster_color G σ v c hu
  rw [mem_kempeCluster_iff] at hu hw
  constructor <;> intro hEq
  · exact hw (hu.trans (SimpleGraph.Adj.reachable ⟨hadj, hu_col, Or.inl hEq⟩))
  · exact hw (hu.trans (SimpleGraph.Adj.reachable ⟨hadj, hu_col, Or.inr hEq⟩))

lemma kempeFlip_self {C : Type*} [DecidableEq C] (G : SimpleGraph V) (σ : V → C) (v : V) (c : C) :
    kempeFlip G σ v c v = c := by
  simp [kempeFlip, self_mem_kempeCluster]

lemma kempeFlip_eq_self_of_eq {C : Type*} [DecidableEq C] (G : SimpleGraph V) (σ : V → C) (v : V) :
    kempeFlip G σ v (σ v) = σ := by
  ext w
  unfold kempeFlip
  split_ifs with hw hcol
  · exact hcol.symm
  · rcases kempeCluster_color G σ v (σ v) hw with h | h <;> exact (hcol h).elim
  · rfl

/-- Flipping a Kempe cluster preserves proper `q`-colorings. -/
theorem kempeFlip_mem_Ω {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (v : V) {c : ℕ} (hc : c ∈ Finset.range q) :
    kempeFlip G σ v c ∈ Ω G (unifList q) := by
  rw [mem_Ω_iff] at hσ ⊢
  refine ⟨fun w => ?_, fun u w huw => ?_⟩
  · unfold kempeFlip
    split_ifs
    · exact hc
    · exact hσ.1 v
    · exact hσ.1 w
  · by_cases hu : u ∈ kempeCluster G σ v c <;> by_cases hw : w ∈ kempeCluster G σ v c
    · have huc := kempeCluster_color G σ v c hu
      have hwc := kempeCluster_color G σ v c hw
      have hne := hσ.2 u w huw
      unfold kempeFlip
      simp only [hu, hw, ↓reduceIte]
      split_ifs with h1 h2 h2
      · exact (hne (h1.trans h2.symm)).elim
      · intro hcv
        rcases hwc with h | h
        · exact h2 h
        · exact hne (h1.trans (hcv.symm.trans h.symm))
      · intro hvc
        rcases huc with h | h
        · exact h1 h
        · exact hne (h.trans (hvc.symm.trans h2.symm))
      · rcases huc with h | h
        · exact (h1 h).elim
        · rcases hwc with h' | h'
          · exact (h2 h').elim
          · exact (hne (h.trans h'.symm)).elim
    · have hb := kempeCluster_boundary G σ v c hu hw huw
      unfold kempeFlip
      simp only [hu, hw, ↓reduceIte]
      split_ifs
      · exact hb.2.symm
      · exact hb.1.symm
    · have hb := kempeCluster_boundary G σ v c hw hu huw.symm
      unfold kempeFlip
      simp only [hu, hw, ↓reduceIte]
      split_ifs
      · exact hb.2
      · exact hb.1
    · unfold kempeFlip
      simp only [hu, hw, ↓reduceIte]
      exact hσ.2 u w huw

lemma kempeGraph_kempeFlip {C : Type*} [DecidableEq C] (G : SimpleGraph V) (σ : V → C)
    (v : V) (c : C) :
    kempeGraph G (kempeFlip G σ v c) c (σ v) = kempeGraph G σ (σ v) c := by
  have hcol : ∀ x : V, (kempeFlip G σ v c x = c ∨ kempeFlip G σ v c x = σ v) ↔
      (σ x = σ v ∨ σ x = c) := by
    intro x
    unfold kempeFlip
    by_cases hx : x ∈ kempeCluster G σ v c
    · simp only [hx, ↓reduceIte]
      constructor
      · intro _; exact kempeCluster_color G σ v c hx
      · intro _; split_ifs <;> simp
    · simp only [hx, ↓reduceIte]
      exact or_comm
  ext x y
  simp only [kempeGraph, hcol]

lemma kempeCluster_kempeFlip {C : Type*} [DecidableEq C] (G : SimpleGraph V) (σ : V → C)
    (v : V) (c : C) :
    kempeCluster G (kempeFlip G σ v c) v (σ v) = kempeCluster G σ v c := by
  ext w
  rw [mem_kempeCluster_iff, mem_kempeCluster_iff, kempeFlip_self, kempeGraph_kempeFlip]

/-- Flipping the same Kempe cluster back is an involution. -/
theorem kempeFlip_invol {C : Type*} [DecidableEq C] (G : SimpleGraph V) (σ : V → C)
    (v : V) (c : C) :
    kempeFlip G (kempeFlip G σ v c) v (σ v) = σ := by
  ext w
  change (if w ∈ kempeCluster G (kempeFlip G σ v c) v (σ v) then
    if kempeFlip G σ v c w = kempeFlip G σ v c v then σ v else kempeFlip G σ v c v
    else kempeFlip G σ v c w) = σ w
  rw [kempeCluster_kempeFlip, kempeFlip_self]
  by_cases hw : w ∈ kempeCluster G σ v c
  · simp only [hw, ↓reduceIte, kempeFlip]
    have hcol := kempeCluster_color G σ v c hw
    by_cases h1 : σ w = σ v
    · simp [h1]
    · have h2 : σ w = c := hcol.resolve_left h1
      by_cases hcv : σ v = c
      · exact (h1 (h2.trans hcv.symm)).elim
      · simp [hcv, Ne.symm hcv, h2]
  · simp [hw, kempeFlip]

lemma kempeCluster_eq_singleton_of_avail {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (v : V) {c : ℕ}
    (hc : c ∈ avail G (unifList q) σ v) :
    kempeCluster G σ v c = {v} := by
  rw [avail, Finset.mem_filter] at hc
  rw [mem_Ω_iff] at hσ
  ext w
  rw [mem_kempeCluster_iff, Finset.mem_singleton]
  constructor
  · intro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ u _ hvu _ =>
      rcases hvu.2.2 with hu1 | hu2
      · exact ((hσ.2 v u hvu.1) hu1.symm).elim
      · exact (hc.2 u hvu.1 hu2).elim
  · rintro rfl
    exact SimpleGraph.Reachable.refl _

lemma kempeFlip_eq_recolor_of_avail {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (v : V) {c : ℕ}
    (hc : c ∈ avail G (unifList q) σ v) :
    kempeFlip G σ v c = recolor σ v c := by
  ext w
  unfold kempeFlip recolor
  rw [kempeCluster_eq_singleton_of_avail hσ v hc]
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw]

/-- Acceptance probability `φ_j / j` for flipping `kempeCluster G σ v c` when `c ≠ σ v`. -/
noncomputable def vigodaFlipProb (G : SimpleGraph V) (φ : ℕ → ℝ)
    (σ : V → ℕ) (v : V) (c : ℕ) : ℝ :=
  if c ≠ σ v then φ (kempeCluster G σ v c).card / ((kempeCluster G σ v c).card : ℝ) else 0

/-- Vigoda flip dynamics kernel `P_{flip}(σ, τ)` with flip parameters `φ`. -/
noncomputable def vigodaFlipKernel (G : SimpleGraph V) (q : ℕ) (φ : ℕ → ℝ)
    (σ τ : V → ℕ) : ℝ :=
  if σ = τ then
    1 - (∑ v : V, ∑ c ∈ Finset.range q, vigodaFlipProb G φ σ v c) /
          ((Fintype.card V : ℝ) * (q : ℝ))
  else
    (∑ v : V, ∑ c ∈ Finset.range q,
      if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0) /
        ((Fintype.card V : ℝ) * (q : ℝ))

/-- Lazy Vigoda flip dynamics kernel `P_{flip}^{lazy} = (1/2)(I + P_{flip})`. -/
noncomputable def lazyVigodaKernel (G : SimpleGraph V) (q : ℕ) (φ : ℕ → ℝ)
    (σ τ : V → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((if σ = τ then 1 else 0) + vigodaFlipKernel G q φ σ τ)

omit [DecidableEq V] in
lemma vigodaFlipProb_nonneg (G : SimpleGraph V) {φ : ℕ → ℝ} (hφ0 : ∀ j, 0 ≤ φ j)
    (σ : V → ℕ) (v : V) (c : ℕ) :
    0 ≤ vigodaFlipProb G φ σ v c := by
  unfold vigodaFlipProb
  split_ifs
  · exact div_nonneg (hφ0 _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
lemma vigodaFlipProb_le_one (G : SimpleGraph V) {φ : ℕ → ℝ} (hφ1 : ∀ j, φ j ≤ 1)
    (σ : V → ℕ) (v : V) (c : ℕ) :
    vigodaFlipProb G φ σ v c ≤ 1 := by
  unfold vigodaFlipProb
  split_ifs
  · have hcard : (1 : ℝ) ≤ ((kempeCluster G σ v c).card : ℝ) :=
      Nat.one_le_cast.mpr (kempeCluster_card_pos G σ v c)
    rw [div_le_one (by linarith)]
    exact (hφ1 _).trans hcard
  · norm_num

lemma vigodaFlipKernel_nonneg (G : SimpleGraph V) {q : ℕ} {φ : ℕ → ℝ}
    [Nonempty V] (hq : 0 < q) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1) (σ τ : V → ℕ) :
    0 ≤ vigodaFlipKernel G q φ σ τ := by
  unfold vigodaFlipKernel
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) * (q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hq)
  split_ifs
  · rw [sub_nonneg, div_le_one hden]
    calc
      ∑ v : V, ∑ c ∈ Finset.range q, vigodaFlipProb G φ σ v c
          ≤ ∑ _v : V, ∑ _c ∈ Finset.range q, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ =>
              vigodaFlipProb_le_one G (fun j => (hφ j).2) σ v c
      _ = (Fintype.card V : ℝ) * (q : ℝ) := by simp
  · refine div_nonneg (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ => ?_) hden.le
    split_ifs
    · exact vigodaFlipProb_nonneg G (fun j => (hφ j).1) σ v c
    · exact le_rfl

lemma vigodaFlipKernel_row_sum {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {φ : ℕ → ℝ}
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) :
    ∑ τ ∈ Ω G (unifList q), vigodaFlipKernel G q φ σ τ = 1 := by
  rw [← Finset.add_sum_erase _ _ hσ]
  have hoff :
      ∑ τ ∈ (Ω G (unifList q)).erase σ, vigodaFlipKernel G q φ σ τ =
        (∑ v : V, ∑ c ∈ Finset.range q, vigodaFlipProb G φ σ v c) /
          ((Fintype.card V : ℝ) * (q : ℝ)) := by
    have hcongr :
        ∑ τ ∈ (Ω G (unifList q)).erase σ, vigodaFlipKernel G q φ σ τ =
        ∑ τ ∈ (Ω G (unifList q)).erase σ,
          (∑ v : V, ∑ c ∈ Finset.range q,
            if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0) /
              ((Fintype.card V : ℝ) * (q : ℝ)) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hne : σ ≠ τ := (Finset.mem_erase.mp hτ).1.symm
      simp [vigodaFlipKernel, hne]
    rw [hcongr, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases hcv : c = σ v
    · subst hcv
      simp [vigodaFlipProb]
    · have hmem : kempeFlip G σ v c ∈ (Ω G (unifList q)).erase σ := by
        rw [Finset.mem_erase]
        refine ⟨?_, kempeFlip_mem_Ω hσ v hc⟩
        intro hEq
        have := congrFun hEq v
        rw [kempeFlip_self] at this
        exact hcv this
      simp [hmem]
  rw [hoff]
  simp only [vigodaFlipKernel, ↓reduceIte]
  ring

lemma vigodaFlipKernel_symm {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {φ : ℕ → ℝ}
    {σ τ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (hτ : τ ∈ Ω G (unifList q)) :
    vigodaFlipKernel G q φ σ τ = vigodaFlipKernel G q φ τ σ := by
  by_cases hEq : σ = τ
  · subst hEq; rfl
  · simp only [vigodaFlipKernel, hEq, Ne.symm hEq, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have hσv : σ v ∈ Finset.range q := ((mem_Ω_iff G (unifList q) σ).mp hσ).1 v
    have hτv : τ v ∈ Finset.range q := ((mem_Ω_iff G (unifList q) τ).mp hτ).1 v
    have h1 :
        ∑ c ∈ Finset.range q, (if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0) =
        if kempeFlip G σ v (τ v) = τ then vigodaFlipProb G φ σ v (τ v) else 0 := by
      rw [← Finset.add_sum_erase _ _ hτv]
      have hrest :
          ∑ c ∈ (Finset.range q).erase (τ v),
            (if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hne : c ≠ τ v := (Finset.mem_erase.mp hc).1
        have hflip_ne : kempeFlip G σ v c ≠ τ := by
          intro h
          have := congrFun h v
          rw [kempeFlip_self] at this
          exact hne this
        simp [hflip_ne]
      rw [hrest, add_zero]
    have h2 :
        ∑ c ∈ Finset.range q, (if kempeFlip G τ v c = σ then vigodaFlipProb G φ τ v c else 0) =
        if kempeFlip G τ v (σ v) = σ then vigodaFlipProb G φ τ v (σ v) else 0 := by
      rw [← Finset.add_sum_erase _ _ hσv]
      have hrest :
          ∑ c ∈ (Finset.range q).erase (σ v),
            (if kempeFlip G τ v c = σ then vigodaFlipProb G φ τ v c else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hne : c ≠ σ v := (Finset.mem_erase.mp hc).1
        have hflip_ne : kempeFlip G τ v c ≠ σ := by
          intro h
          have := congrFun h v
          rw [kempeFlip_self] at this
          exact hne this
        simp [hflip_ne]
      rw [hrest, add_zero]
    rw [h1, h2]
    have hiff : kempeFlip G σ v (τ v) = τ ↔ kempeFlip G τ v (σ v) = σ := by
      constructor <;> intro h
      · rw [← h]; exact kempeFlip_invol G σ v (τ v)
      · rw [← h]; exact kempeFlip_invol G τ v (σ v)
    split_ifs with ha hb hb
    · unfold vigodaFlipProb
      have hne_col : τ v ≠ σ v := by
        intro hcol
        rw [hcol, kempeFlip_eq_self_of_eq] at ha
        exact hEq ha
      have hclus : kempeCluster G τ v (σ v) = kempeCluster G σ v (τ v) := by
        conv_lhs => rw [← ha]
        exact kempeCluster_kempeFlip G σ v (τ v)
      simp [hne_col, Ne.symm hne_col, hclus]
    · exact (hb (hiff.mp ha)).elim
    · exact (ha (hiff.mpr hb)).elim
    · rfl

/-- The lazy Vigoda flip dynamics chain on `Ω(G, q)` is uniform-reversible and PSD. -/
theorem lazyVigoda_isRevPSD {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {φ : ℕ → ℝ}
    [Nonempty V] (hq : 0 < q) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1) :
    IsRevPSDChain (Ω G (unifList q)) (lazyVigodaKernel G q φ) where
  nonneg := by
    intro σ _ τ _
    unfold lazyVigodaKernel
    refine mul_nonneg (by norm_num) (add_nonneg ?_ (vigodaFlipKernel_nonneg G hq hφ σ τ))
    split_ifs <;> norm_num
  row_sum := by
    intro σ hσ
    unfold lazyVigodaKernel
    rw [← Finset.mul_sum, Finset.sum_add_distrib, vigodaFlipKernel_row_sum hσ]
    simp [hσ]
    ring
  symm := by
    intro σ hσ τ hτ
    unfold lazyVigodaKernel
    rw [vigodaFlipKernel_symm hσ hτ]
    by_cases h : σ = τ <;> simp [h, Ne.symm]
  psd := fun f =>
    lazy_psd_of_rev
      (fun σ _ τ _ => vigodaFlipKernel_nonneg G hq hφ σ τ)
      (fun σ hσ => vigodaFlipKernel_row_sum hσ)
      (fun σ hσ τ hτ => vigodaFlipKernel_symm hσ hτ) f

/-- Every off-diagonal Metropolis transition probability is dominated by `P_{flip}` when `φ 1 = 1`. -/
lemma metropolisKernel_le_vigodaFlipKernel {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {φ : ℕ → ℝ} (hφ0 : ∀ j, 0 ≤ φ j) (hφ1 : φ 1 = 1)
    {σ τ : V → ℕ} (hσ : σ ∈ Ω G (unifList q)) (hne : σ ≠ τ) :
    metropolisKernel G q σ τ ≤ vigodaFlipKernel G q φ σ τ := by
  unfold metropolisKernel vigodaFlipKernel
  simp only [hne, ↓reduceIte]
  have h1 : (∑ v : V, siteMetropolisKernel G q v σ τ) / (Fintype.card V : ℝ) =
      (∑ v : V, if τ v ∈ avail G (unifList q) σ v ∧ recolor σ v (τ v) = τ then (1 : ℝ) else 0) /
        ((Fintype.card V : ℝ) * (q : ℝ)) := by
    have hcongr :
        ∑ v : V, siteMetropolisKernel G q v σ τ =
        (∑ v : V, if τ v ∈ avail G (unifList q) σ v ∧ recolor σ v (τ v) = τ then (1 : ℝ) else 0) /
          (q : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [siteMetropolisKernel_offDiag v hne]
      split_ifs <;> simp
    rw [hcongr, div_div, mul_comm]
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h
  · have hτv_mem : τ v ∈ Finset.range q := avail_subset_range G q σ v h.1
    have hτv_ne : τ v ≠ σ v := by
      intro hEq
      have : recolor σ v (τ v) = σ := by
        rw [hEq]
        ext w; by_cases hw : w = v <;> simp [recolor, hw]
      exact hne (this.symm.trans h.2)
    have hclus : kempeCluster G σ v (τ v) = {v} := kempeCluster_eq_singleton_of_avail hσ v h.1
    have hflip : kempeFlip G σ v (τ v) = τ := by
      rw [kempeFlip_eq_recolor_of_avail hσ v h.1, h.2]
    have hprob : vigodaFlipProb G φ σ v (τ v) = 1 := by
      unfold vigodaFlipProb
      simp [hτv_ne, hclus, hφ1]
    have hsingle :
        (if kempeFlip G σ v (τ v) = τ then vigodaFlipProb G φ σ v (τ v) else 0) ≤
          ∑ c ∈ Finset.range q,
            if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0 :=
      Finset.single_le_sum
        (f := fun c => if kempeFlip G σ v c = τ then vigodaFlipProb G φ σ v c else 0)
        (fun c _ => by split_ifs; exact vigodaFlipProb_nonneg G hφ0 σ v c; exact le_rfl)
        hτv_mem
    simpa [hflip, hprob] using hsingle
  · refine Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · exact vigodaFlipProb_nonneg G hφ0 σ v c
    · exact le_rfl

/-- **Lazy Vigoda flip dynamics spectral gap** (Step 4 of Theorem A): when `q ≥ (5/4)Δ`,
`φ_j ∈ [0, 1]`, and `φ_1 = 1`, `gap(P_{flip}^{lazy}) ≥ κ / (10 |V|)`. -/
theorem lazyVigoda_gap {G : SimpleGraph V} [DecidableRel G.Adj] {Δ q : ℕ} {κ : ℝ}
    {φ : ℕ → ℝ} [Nonempty V] (hΔ : 0 < Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hq : (5 : ℝ) / 4 * (Δ : ℝ) ≤ (q : ℝ))
    (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1) (hφ1 : φ 1 = 1)
    (hgap : HasUnitRateGap G (unifList q) κ) :
    HasChainGap (Ω G (unifList q)) (lazyVigodaKernel G q φ)
      (κ / (10 * (Fintype.card V : ℝ))) := by
  have hq_pos : 0 < q := by
    have h1 : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have h2 : (0 : ℝ) < (q : ℝ) := by linarith
    exact Nat.cast_pos.mp h2
  have hMetPSD := metropolis_isRevPSD (G := G) hq_pos
  have hMetGap := metropolis_gap hΔ hdeg hq hgap
  intro f
  have hlazy_dir :
      finInner (Ω G (unifList q)) f
        (fun σ => f σ - markovApply (Ω G (unifList q)) (lazyVigodaKernel G q φ) f σ) =
      (1 / 2 : ℝ) * finInner (Ω G (unifList q)) f
        (fun σ => f σ - markovApply (Ω G (unifList q)) (vigodaFlipKernel G q φ) f σ) := by
    have hdiff : ∀ σ ∈ Ω G (unifList q),
        f σ - markovApply (Ω G (unifList q)) (lazyVigodaKernel G q φ) f σ =
          (1 / 2 : ℝ) * (f σ - markovApply (Ω G (unifList q)) (vigodaFlipKernel G q φ) f σ) := by
      intro σ hσ
      unfold markovApply lazyVigodaKernel
      simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      simp [hσ]
      ring
    rw [finInner_congr _ (fun _ _ => rfl) hdiff]
    unfold finInner
    rw [← finE_smul]
    exact finE_congr _ fun σ _ => by ring
  rw [hlazy_dir]
  have hmono :
      finInner (Ω G (unifList q)) f
        (fun σ => f σ - markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ) ≤
      finInner (Ω G (unifList q)) f
        (fun σ => f σ - markovApply (Ω G (unifList q)) (vigodaFlipKernel G q φ) f σ) :=
    rev_dirichlet_mono
      hMetPSD.row_sum hMetPSD.symm
      (fun σ hσ => vigodaFlipKernel_row_sum hσ)
      (fun σ hσ τ hτ => vigodaFlipKernel_symm hσ hτ)
      (fun σ hσ τ _ hne => metropolisKernel_le_vigodaFlipKernel (fun j => (hφ j).1) hφ1 hσ hne) f
  have hMet_f := hMetGap f
  calc
    κ / (10 * (Fintype.card V : ℝ)) * finVar (Ω G (unifList q)) f
        = (1 / 2 : ℝ) * (κ / (5 * (Fintype.card V : ℝ)) * finVar (Ω G (unifList q)) f) := by ring
    _ ≤ (1 / 2 : ℝ) * finInner (Ω G (unifList q)) f
          (fun σ => f σ - markovApply (Ω G (unifList q)) (metropolisKernel G q) f σ) :=
          mul_le_mul_of_nonneg_left hMet_f (by norm_num)
    _ ≤ (1 / 2 : ℝ) * finInner (Ω G (unifList q)) f
          (fun σ => f σ - markovApply (Ω G (unifList q)) (vigodaFlipKernel G q φ) f σ) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- **Mixing time for `q`-coloring chains** (Part (2) of Theorem A): any reversible PSD chain on
`Ω(G, q)` with spectral gap `≥ c_gap / |V|` mixes within `ε` in
`(|V| / c_gap) * ((|V| / 2) ln q + ln(1 / (2ε)))` steps. -/
theorem qColoring_mixing_of_gap {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {M : (V → ℕ) → (V → ℕ) → ℝ} {c_gap ε : ℝ} [Nonempty V]
    (hc : 0 < c_gap) (hε : 0 < ε)
    (hM : IsRevPSDChain (Ω G (unifList q)) M)
    (hgap : HasChainGap (Ω G (unifList q)) M (c_gap / (Fintype.card V : ℝ)))
    {σ₀ : V → ℕ} (hσ₀ : σ₀ ∈ Ω G (unifList q)) {t : ℕ}
    (ht : ((Fintype.card V : ℝ) / c_gap) *
      (((Fintype.card V : ℝ) / 2) * Real.log (q : ℝ) + Real.log (1 / (2 * ε))) ≤ (t : ℝ)) :
    tvDist (Ω G (unifList q)) (fun y => markovPow (Ω G (unifList q)) M t σ₀ y) ≤ ε := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mixing_of_chain_gap_list (div_pos hc hn) hε hM hgap hσ₀ ?_
  have hsum_log : ∑ v : V, Real.log ((unifList q v).card : ℝ) =
      (Fintype.card V : ℝ) * Real.log (q : ℝ) := by
    simp [unifList, Finset.card_range]
  rw [hsum_log, one_div_div]
  linarith

end MetropolisAndVigoda

/-! ### Section 4: Uniform Marginals and Multi-Spin Spectral Independence -/

section MarginalsAndSpectralIndependence

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Single-site color marginal `μ(σ_v = c)`. -/
noncomputable def colorMarg (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (v : V) (c : C) : ℝ :=
  finE (Ω G L) (fun σ => if σ v = c then 1 else 0)

/-- Pairwise color joint marginal `μ(σ_u = a, σ_v = b)`. -/
noncomputable def colorJointMarg (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : V) (a : C) (v : V) (b : C) : ℝ :=
  finE (Ω G L) (fun σ => if σ u = a ∧ σ v = b then 1 else 0)

/-- Single-site conditioning identity: if `g` does not depend on `u`, then
`∑_{σ ∈ Ω, σ_u = c} g(σ) = ∑_{σ ∈ Ω, c ∈ A_u(σ)} p_u(σ) g(σ)`. -/
private lemma sum_cond_site {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (u : V) (c : C) (g : (V → C) → ℝ)
    (hg : ∀ σ ∈ Ω G L, ∀ b ∈ avail G L σ u, g (recolor σ u b) = g σ) :
    ∑ σ ∈ Ω G L, (if σ u = c then g σ else 0) =
      ∑ σ ∈ Ω G L, (if c ∈ avail G L σ u then pInv G L σ u * g σ else 0) := by
  let ind : (V → C) → ℝ := fun σ => if σ u = c then 1 else 0
  have hPg : ∀ σ ∈ Ω G L, Pv G L u g σ = g σ := by
    intro σ hσ
    unfold Pv availCard
    have hcongr : ∑ b ∈ avail G L σ u, g (recolor σ u b) = ∑ _b ∈ avail G L σ u, g σ :=
      Finset.sum_congr rfl fun b hb => hg σ hσ b hb
    have hpos : ((avail G L σ u).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (availCard_pos hσ u).ne'
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]
  have hPind : ∀ σ : V → C, Pv G L u ind σ = if c ∈ avail G L σ u then pInv G L σ u else 0 := by
    intro σ
    unfold Pv ind pInv
    have hcongr :
        ∑ b ∈ avail G L σ u, (if (recolor σ u b) u = c then (1 : ℝ) else 0) =
        ∑ b ∈ avail G L σ u, (if b = c then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun b _ => by simp [recolor]
    rw [hcongr]
    split_ifs with hc
    · simp [hc, one_div]
    · have hzero : ∑ b ∈ avail G L σ u, (if b = c then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hne : b ≠ c := fun hEq => hc (hEq ▸ hb)
          simp [hne]
      rw [hzero, zero_div]
  have h1 : ∑ σ ∈ Ω G L, (if σ u = c then g σ else 0) = ∑ σ ∈ Ω G L, Pv G L u g σ * ind σ := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hPg σ hσ]
    simp only [ind]
    split_ifs <;> ring
  rw [h1, ← sum_mul_Pv_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hPind σ]
  split_ifs <;> ring

/-- Elementary inequality `e^{-2t} ≤ 1 - t` for `0 ≤ t ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  set x : ℝ := 2 * t
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hser : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpoly : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2) := by
    have : (1 - x / 2) * (1 + x + x ^ 2 / 2) - 1 = (x / 4) * (2 - x ^ 2) := by ring
    nlinarith
  have hprod : 1 ≤ (1 - x / 2) * Real.exp x :=
    hpoly.trans (mul_le_mul_of_nonneg_left hser (by linarith))
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hprod hexp_pos.le
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hgoal : Real.exp (-x) ≤ 1 - x / 2 := by
    calc
      Real.exp (-x) = 1 * Real.exp (-x) := (one_mul _).symm
      _ ≤ (1 - x / 2) * Real.exp x * Real.exp (-x) := hmul
      _ = (1 - x / 2) * (Real.exp x * Real.exp (-x)) := by ring
      _ = 1 - x / 2 := by rw [hcancel, mul_one]
  have h1 : -x = -2 * t := by dsimp only [x]; ring
  have h2 : 1 - x / 2 = 1 - t := by dsimp only [x]; ring
  rwa [h1, h2] at hgoal

omit [DecidableEq V] [DecidableEq C] in
lemma deg_add_two_le_of_five_quarters {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {Δ : ℕ} (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    ∀ v, G.degree v + 2 ≤ (L v).card := by
  intro v
  have h1 : (G.degree v : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg v)
  have h2 : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h3 : ((G.degree v + 2 : ℕ) : ℝ) ≤ ((L v).card : ℝ) := by
    push_cast
    linarith [hL v]
  exact Nat.cast_le.mp h3

/-- **Uniform marginal lower bound** (Step 5 of Theorem A): when `Δ ≥ 8`, `deg(v) ≤ Δ`, and
`|L_v| ≥ (5/4)Δ`, every `v ∈ V` and `c ∈ L_v` satisfy `μ(σ_v = c) ≥ e^{-8} / |L_v|`. -/
theorem uniform_marginal_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {Δ : ℕ} (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) (v : V) {c : C} (hc : c ∈ L v) :
    Real.exp (-8) / ((L v).card : ℝ) ≤ colorMarg G L v c := by
  have hL2 := deg_add_two_le_of_five_quarters hΔ hdeg hL
  have hΩ_pos : (0 : ℝ) < ((Ω G L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Ω_nonempty hL2))
  have hΔR : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hpInv_le : ∀ (u : V) (σ : V → C), pInv G L σ u ≤ 4 / (Δ : ℝ) := by
    intro u σ
    have hdu : G.degree u ≤ (L u).card := by have := hL2 u; omega
    have hav : (L u).card - G.degree u ≤ availCard G L σ u := availCard_ge_sub_degree G L σ u
    have havR : (Δ : ℝ) / 4 ≤ (availCard G L σ u : ℝ) := by
      have h1 : (((L u).card - G.degree u : ℕ) : ℝ) ≤ (availCard G L σ u : ℝ) :=
        Nat.cast_le.mpr hav
      rw [Nat.cast_sub hdu] at h1
      have h2 : (G.degree u : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg u)
      linarith [hL u]
    unfold pInv
    rw [div_le_div_iff₀ (by linarith) hΔpos]
    linarith
  let indAvoid : Finset V → (V → C) → ℝ := fun S σ => if ∀ w ∈ S, σ w ≠ c then 1 else 0
  have hind_bound : ∀ S : Finset V,
      (1 - 4 / (Δ : ℝ)) ^ S.card * ((Ω G L).card : ℝ) ≤ ∑ σ ∈ Ω G L, indAvoid S σ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [indAvoid]
    | @insert u S hu ih =>
      rw [Finset.card_insert_of_notMem hu, pow_succ', mul_assoc]
      have hdep : ∀ σ ∈ Ω G L, ∀ b ∈ avail G L σ u,
          indAvoid S (recolor σ u b) = indAvoid S σ := by
        intro σ _ b _
        dsimp only [indAvoid]
        congr 1
        refine propext ⟨fun h w hw => ?_, fun h w hw => ?_⟩
        · have hwu : w ≠ u := fun hEq => hu (hEq ▸ hw)
          simpa [recolor, hwu] using h w hw
        · have hwu : w ≠ u := fun hEq => hu (hEq ▸ hw)
          simpa [recolor, hwu] using h w hw
      have hsplit : ∀ σ : V → C,
          indAvoid (insert u S) σ = indAvoid S σ - (if σ u = c then indAvoid S σ else 0) := by
        intro σ
        dsimp only [indAvoid]
        by_cases hS : ∀ w ∈ S, σ w ≠ c
        · by_cases huc : σ u = c
          · simp [huc]
          · simp [huc]
        · simp [hS]
      have hcond : ∑ σ ∈ Ω G L, (if σ u = c then indAvoid S σ else 0) ≤
          (4 / (Δ : ℝ)) * ∑ σ ∈ Ω G L, indAvoid S σ := by
        rw [sum_cond_site u c (indAvoid S) hdep, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ => ?_
        have hind_nn : 0 ≤ indAvoid S σ := by dsimp only [indAvoid]; split_ifs <;> norm_num
        split_ifs
        · exact mul_le_mul_of_nonneg_right (hpInv_le u σ) hind_nn
        · exact mul_nonneg (by positivity) hind_nn
      have hsum_ins : ∑ σ ∈ Ω G L, indAvoid (insert u S) σ =
          (∑ σ ∈ Ω G L, indAvoid S σ) - ∑ σ ∈ Ω G L, (if σ u = c then indAvoid S σ else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ => hsplit σ
      have hstep : (1 - 4 / (Δ : ℝ)) * ∑ σ ∈ Ω G L, indAvoid S σ ≤
          ∑ σ ∈ Ω G L, indAvoid (insert u S) σ := by
        rw [hsum_ins]; linarith
      have hbase_nn : 0 ≤ 1 - 4 / (Δ : ℝ) := by
        rw [sub_nonneg, div_le_one hΔpos]; linarith
      exact (mul_le_mul_of_nonneg_left ih hbase_nn).trans hstep
  have hneigh := hind_bound (G.neighborFinset v)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hneigh
  have hbase_nn : 0 ≤ 1 - 4 / (Δ : ℝ) := by rw [sub_nonneg, div_le_one hΔpos]; linarith
  have hbase_le1 : 1 - 4 / (Δ : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 4 / (Δ : ℝ) := by positivity
    linarith
  have hpow_le : (1 - 4 / (Δ : ℝ)) ^ Δ ≤ (1 - 4 / (Δ : ℝ)) ^ G.degree v :=
    pow_le_pow_of_le_one hbase_nn hbase_le1 (hdeg v)
  have havail_iff : ∀ σ : V → C,
      c ∈ avail G L σ v ↔ ∀ w ∈ G.neighborFinset v, σ w ≠ c := by
    intro σ
    simp [avail, hc, SimpleGraph.mem_neighborFinset]
  have hLv_pos : (0 : ℝ) < ((L v).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩)
  have hmarg_ge :
      ((1 - 4 / (Δ : ℝ)) ^ Δ * ((Ω G L).card : ℝ)) / ((L v).card : ℝ) ≤
        ∑ σ ∈ Ω G L, (if σ v = c then (1 : ℝ) else 0) := by
    rw [sum_cond_site v c (fun _ => 1) (fun _ _ _ _ => rfl)]
    have h1 :
        (∑ σ ∈ Ω G L, indAvoid (G.neighborFinset v) σ) / ((L v).card : ℝ) ≤
          ∑ σ ∈ Ω G L, (if c ∈ avail G L σ v then pInv G L σ v * 1 else 0) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun σ hσ => ?_
      dsimp only [indAvoid]
      by_cases hav : c ∈ avail G L σ v
      · have hav' : ∀ w ∈ G.neighborFinset v, σ w ≠ c := (havail_iff σ).mp hav
        rw [if_pos hav', if_pos hav, mul_one]
        unfold pInv availCard
        have hle : ((avail G L σ v).card : ℝ) ≤ ((L v).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        have hpos : (0 : ℝ) < ((avail G L σ v).card : ℝ) :=
          Nat.cast_pos.mpr (availCard_pos hσ v)
        exact one_div_le_one_div_of_le hpos hle
      · have hav' : ¬ ∀ w ∈ G.neighborFinset v, σ w ≠ c := fun h => hav ((havail_iff σ).mpr h)
        rw [if_neg hav', if_neg hav, zero_div]
    calc
      ((1 - 4 / (Δ : ℝ)) ^ Δ * ((Ω G L).card : ℝ)) / ((L v).card : ℝ)
          ≤ ((1 - 4 / (Δ : ℝ)) ^ G.degree v * ((Ω G L).card : ℝ)) / ((L v).card : ℝ) := by
            gcongr
      _ ≤ (∑ σ ∈ Ω G L, indAvoid (G.neighborFinset v) σ) / ((L v).card : ℝ) :=
            div_le_div_of_nonneg_right hneigh hLv_pos.le
      _ ≤ ∑ σ ∈ Ω G L, (if c ∈ avail G L σ v then pInv G L σ v * 1 else 0) := h1
  have hexp_le : Real.exp (-8) ≤ (1 - 4 / (Δ : ℝ)) ^ Δ := by
    have ht0 : 0 ≤ 4 / (Δ : ℝ) := by positivity
    have ht1 : 4 / (Δ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hΔpos (by norm_num)]; linarith
    have hbase := exp_neg_two_mul_le_one_sub ht0 ht1
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase Δ
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (Δ : ℝ) * (-2 * (4 / (Δ : ℝ))) = -8 := by field_simp [hΔpos.ne']; ring
    rwa [hmul] at hpow
  unfold colorMarg finE
  calc
    Real.exp (-8) / ((L v).card : ℝ)
        ≤ (1 - 4 / (Δ : ℝ)) ^ Δ / ((L v).card : ℝ) :=
          div_le_div_of_nonneg_right hexp_le hLv_pos.le
    _ = (((1 - 4 / (Δ : ℝ)) ^ Δ * ((Ω G L).card : ℝ)) / ((L v).card : ℝ)) / ((Ω G L).card : ℝ) := by
          field_simp [hΩ_pos.ne', hLv_pos.ne']
    _ ≤ (∑ σ ∈ Ω G L, if σ v = c then (1 : ℝ) else 0) / ((Ω G L).card : ℝ) :=
          div_le_div_of_nonneg_right hmarg_ge hΩ_pos.le

lemma colorMarg_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {Δ : ℕ} (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ)) (v : V) {c : C} (hc : c ∈ L v) :
    0 < colorMarg G L v c := by
  have hLv_pos : (0 : ℝ) < ((L v).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩)
  exact lt_of_lt_of_le (div_pos (Real.exp_pos _) hLv_pos)
    (uniform_marginal_lower_bound hΔ hdeg hL v hc)

/-- Valid vertex-color pairs `U = {(v, c) : v ∈ V, c ∈ L_v}`. -/
abbrev ColorSite (L : V → Finset C) := {p : V × C // p.2 ∈ L p.1}

/-- `Fintype` instance on `ColorSite L` without requiring `Fintype C`. -/
instance instFintypeColorSite (L : V → Finset C) : Fintype (ColorSite L) :=
  Fintype.ofFinset (p := {p : V × C | p.2 ∈ L p.1})
    (Finset.univ.biUnion (fun v : V => (L v).image (Prod.mk v))) (by
    intro ⟨v, c⟩
    simp)

lemma sum_colorSite_eq {β : Type*} [AddCommMonoid β] (L : V → Finset C)
    (F : V → C → β) :
    ∑ x : ColorSite L, F x.1.1 x.1.2 = ∑ v : V, ∑ c ∈ L v, F v c := by
  let S : Finset (V × C) := Finset.univ.biUnion (fun v : V => (L v).image (Prod.mk v))
  have h1 : ∑ x : ColorSite L, F x.1.1 x.1.2 = ∑ p ∈ S, F p.1 p.2 := by
    simpa [S, instFintypeColorSite] using
      (Finset.sum_subtype S (p := fun p : V × C => p.2 ∈ L p.1)
        (f := fun p : V × C => F p.1 p.2) (fun ⟨v, c⟩ => by simp [S])).symm
  rw [h1]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
      (fun v : V => (L v).image (Prod.mk v)) := by
    intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpu hpv
    rw [Finset.mem_image] at hpu hpv
    obtain ⟨a, _, rfl⟩ := hpu
    obtain ⟨b, _, hEq⟩ := hpv
    exact huv (Prod.mk.inj hEq).1.symm
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_image]
  intro a _ b _ hEq
  exact (Prod.mk.inj hEq).2

/-- Multi-spin pairwise influence matrix `Ψ_μ((u, a), (v, b))`. -/
noncomputable def multiInfMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) : Matrix (ColorSite L) (ColorSite L) ℝ :=
  fun x y =>
    if x.1.1 = y.1.1 then 0
    else colorJointMarg G L x.1.1 x.1.2 y.1.1 y.1.2 / colorMarg G L x.1.1 x.1.2 -
      colorMarg G L y.1.1 y.1.2

/-- Similarity-symmetrized pairwise influence matrix `D_μ^{1/2} Ψ_μ D_μ^{-1/2}`. -/
noncomputable def multiInfSymm (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) : Matrix (ColorSite L) (ColorSite L) ℝ :=
  fun x y =>
    Real.sqrt (colorMarg G L x.1.1 x.1.2) * multiInfMatrix G L x y /
      Real.sqrt (colorMarg G L y.1.1 y.1.2)

lemma colorJointMarg_symm (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : V) (a : C) (v : V) (b : C) :
    colorJointMarg G L u a v b = colorJointMarg G L v b u a := by
  unfold colorJointMarg
  exact finE_congr _ fun σ _ => by simp [and_comm]

lemma multiInfSymm_isSymm {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hpos : ∀ x : ColorSite L, 0 < colorMarg G L x.1.1 x.1.2) :
    (multiInfSymm G L).IsSymm := by
  ext x y
  show multiInfSymm G L y x = multiInfSymm G L x y
  unfold multiInfSymm multiInfMatrix
  by_cases huv : x.1.1 = y.1.1
  · simp [huv]
  · simp only [huv, Ne.symm huv, ↓reduceIte]
    have hx := hpos x
    have hy := hpos y
    have hsx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsy : Real.sqrt (colorMarg G L y.1.1 y.1.2) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hsqx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ^ 2 = colorMarg G L x.1.1 x.1.2 :=
      Real.sq_sqrt hx.le
    have hsqy : Real.sqrt (colorMarg G L y.1.1 y.1.2) ^ 2 = colorMarg G L y.1.1 y.1.2 :=
      Real.sq_sqrt hy.le
    rw [colorJointMarg_symm G L y.1.1 y.1.2 x.1.1 x.1.2]
    field_simp [hx.ne', hy.ne', hsx, hsy]
    rw [hsqx, hsqy]
    ring

/-- Law of total variance for a single site: `‖Q_v g‖² ≤ Var(g)`. -/
private lemma finNormSq_Qv_le_finVar {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (v : V) (g : (V → C) → ℝ) :
    finNormSq (Ω G L) (Qv G L v g) ≤ finVar (Ω G L) g := by
  let g0 : (V → C) → ℝ := fun σ => g σ - finE (Ω G L) g
  have hQeq : finNormSq (Ω G L) (Qv G L v g) = finNormSq (Ω G L) (Qv G L v g0) := by
    unfold finNormSq
    exact finInner_congr _ (fun σ hσ => (Qv_sub_const hσ v g _).symm)
      (fun σ hσ => (Qv_sub_const hσ v g _).symm)
  have horth : finInner (Ω G L) (Pv G L v g0) (Qv G L v g0) = 0 := by
    rw [← finInner_Pv_selfAdj]
    unfold finInner
    have hzero : ∀ σ ∈ Ω G L, Pv G L v (Qv G L v g0) σ = 0 := by
      intro σ hσ
      unfold Qv
      rw [Pv_sub, Pv_idem hσ, sub_self]
    unfold finE
    have hsum : ∑ σ ∈ Ω G L, g0 σ * Pv G L v (Qv G L v g0) σ = 0 :=
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero]
    rw [hsum, zero_div]
  have hpyth : finVar (Ω G L) g =
      finNormSq (Ω G L) (Pv G L v g0) + finNormSq (Ω G L) (Qv G L v g0) := by
    have hsplit : ∀ σ, g0 σ * g0 σ =
        Pv G L v g0 σ * Pv G L v g0 σ + 2 * (Pv G L v g0 σ * Qv G L v g0 σ) +
          Qv G L v g0 σ * Qv G L v g0 σ := by
      intro σ; unfold Qv; ring
    unfold finVar finNormSq finInner
    have : finE (Ω G L) (fun σ => g0 σ * g0 σ) =
        finE (Ω G L) (fun σ => Pv G L v g0 σ * Pv G L v g0 σ) +
        2 * finE (Ω G L) (fun σ => Pv G L v g0 σ * Qv G L v g0 σ) +
        finE (Ω G L) (fun σ => Qv G L v g0 σ * Qv G L v g0 σ) := by
      rw [finE_congr _ (fun σ _ => hsplit σ), finE_add, finE_add, finE_smul]
    change finE (Ω G L) (fun σ => g0 σ * g0 σ) = _
    rw [this]
    change _ + 2 * finInner (Ω G L) (Pv G L v g0) (Qv G L v g0) + _ = _
    rw [horth]
    ring
  rw [hQeq, hpyth]
  linarith [finNormSq_nonneg (Ω G L) (Pv G L v g0)]

/-- **Part (3) of Theorem A (Multi-Spin Spectral Independence)**:
under `Δ ≥ 8`, `deg(v) ≤ Δ`, `|L_v| ≥ (5/4)Δ`, `0 < κ`, and `HasUnitRateGap G L κ`:
1. The similarity-symmetrized matrix `D_μ^{1/2} Ψ_μ D_μ^{-1/2}` is symmetric.
2. The quadratic form of `D_μ Ψ_μ` is bounded by `(1/κ - 1) D_μ`.
3. Every real eigenvalue `λ` of `Ψ_μ` satisfies `λ ≤ 1/κ - 1`.
4. Every complex eigenvalue `μ_ev` of `Ψ_μ` is real (`μ_ev.im = 0`) and satisfies `μ_ev.re ≤ 1/κ - 1`. -/
theorem spectral_independence_of_gap {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset C} {Δ : ℕ} {κ : ℝ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hκ : 0 < κ) (hgap : HasUnitRateGap G L κ) :
    (multiInfSymm G L).IsSymm ∧
    (∀ w : ColorSite L → ℝ,
      ∑ x : ColorSite L, ∑ y : ColorSite L,
        w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y ≤
      (1 / κ - 1) * ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2) ∧
    (∀ (lam : ℝ) (v : ColorSite L → ℝ), v ≠ 0 →
      (multiInfMatrix G L).mulVec v = lam • v → lam ≤ 1 / κ - 1) ∧
    (∀ (μ_ev : ℂ) (v : ColorSite L → ℂ), v ≠ 0 →
      ((multiInfMatrix G L).map Complex.ofReal).mulVec v = μ_ev • v →
      μ_ev.im = 0 ∧ μ_ev.re ≤ 1 / κ - 1) := by
  have hL2 := deg_add_two_le_of_five_quarters hΔ hdeg hL
  have hΩ : (Ω G L).Nonempty := Ω_nonempty hL2
  have hpos : ∀ x : ColorSite L, 0 < colorMarg G L x.1.1 x.1.2 :=
    fun x => colorMarg_pos hΔ hdeg hL x.1.1 x.2
  have hSymm : (multiInfSymm G L).IsSymm := multiInfSymm_isSymm hpos
  have hQuad : ∀ w : ColorSite L → ℝ,
      ∑ x : ColorSite L, ∑ y : ColorSite L,
        w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y ≤
      (1 / κ - 1) * ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2 := by
    intro w
    by_cases hV : IsEmpty V
    · have : IsEmpty (ColorSite L) := ⟨fun x => hV.false x.1.1⟩
      simp
    · rw [not_isEmpty_iff] at hV
      -- First prove κ ≤ 1 automatically using a single-site indicator test function.
      have hκ1 : κ ≤ 1 := by
        obtain ⟨v₀⟩ := hV
        have hcard_ge : 2 ≤ (L v₀).card := by have := hL2 v₀; omega
        obtain ⟨c₀, hc₀, c₁, hc₁, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L v₀).card)
        let f₀ : (V → C) → ℝ := fun σ => if σ v₀ = c₀ then 1 else 0
        have hp₀ : 0 < colorMarg G L v₀ c₀ := colorMarg_pos hΔ hdeg hL v₀ hc₀
        have hp₁ : 0 < colorMarg G L v₀ c₁ := colorMarg_pos hΔ hdeg hL v₀ hc₁
        have hp_lt : colorMarg G L v₀ c₀ < 1 := by
          have hsum_le : colorMarg G L v₀ c₀ + colorMarg G L v₀ c₁ ≤ 1 := by
            unfold colorMarg
            rw [← finE_add]
            calc
              finE (Ω G L) (fun σ => (if σ v₀ = c₀ then (1 : ℝ) else 0) +
                  (if σ v₀ = c₁ then (1 : ℝ) else 0))
                  ≤ finE (Ω G L) (fun _ => (1 : ℝ)) := by
                    refine finE_mono _ fun σ _ => ?_
                    split_ifs with h1 h2
                    · exact (hcne (h1.symm.trans h2)).elim
                    · norm_num
                    · norm_num
                    · norm_num
              _ = 1 := finE_const (Ω G L) hΩ 1
          linarith
        have hvar_pos : 0 < finVar (Ω G L) f₀ := by
          rw [finVar_eq_sub_sq _ hΩ]
          have hnorm : finNormSq (Ω G L) f₀ = colorMarg G L v₀ c₀ := by
            unfold finNormSq finInner colorMarg
            exact finE_congr _ fun σ _ => by dsimp only [f₀]; split_ifs <;> ring
          have hmean : finE (Ω G L) f₀ = colorMarg G L v₀ c₀ := rfl
          rw [hnorm, hmean]
          nlinarith
        have hdir_le : finInner (Ω G L) f₀ (Lop G L f₀) ≤ finVar (Ω G L) f₀ := by
          rw [finInner_Lop_eq_sum_normSq]
          have hother : ∀ v : V, v ≠ v₀ → finNormSq (Ω G L) (Qv G L v f₀) = 0 := by
            intro v hv
            unfold finNormSq finInner finE
            have hzero : ∀ σ ∈ Ω G L, Qv G L v f₀ σ = 0 := by
              intro σ hσ
              unfold Qv Pv availCard
              have hcongr : ∑ b ∈ avail G L σ v, f₀ (recolor σ v b) =
                  ∑ _b ∈ avail G L σ v, f₀ σ :=
                Finset.sum_congr rfl fun b _ => by simp [f₀, recolor, hv.symm]
              have hne : ((avail G L σ v).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne, sub_self]
            have hsum : ∑ σ ∈ Ω G L, Qv G L v f₀ σ * Qv G L v f₀ σ = 0 :=
              Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul]
            rw [hsum, zero_div]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have her : ∑ v ∈ Finset.univ.erase v₀, finNormSq (Ω G L) (Qv G L v f₀) = 0 :=
            Finset.sum_eq_zero fun v hv => hother v (Finset.mem_erase.mp hv).1
          rw [her, add_zero]
          exact finNormSq_Qv_le_finVar v₀ f₀
        have hgap₀ := hgap f₀
        nlinarith
      -- Linear test function f_w(σ) = ∑_v w(v, σ v).
      let wExt : V → C → ℝ := fun v c => if h : c ∈ L v then w ⟨(v, c), h⟩ else 0
      let fw : (V → C) → ℝ := fun σ => ∑ v : V, wExt v (σ v)
      have hsite_mean : ∀ v : V,
          finE (Ω G L) (fun σ => wExt v (σ v)) = ∑ c ∈ L v, colorMarg G L v c * wExt v c := by
        intro v
        have h1 : ∀ σ ∈ Ω G L,
            wExt v (σ v) = ∑ c ∈ L v, (if σ v = c then (1 : ℝ) else 0) * wExt v c := by
          intro σ hσ
          have hv : σ v ∈ L v := ((mem_Ω_iff G L σ).mp hσ).1 v
          simp [hv]
        rw [finE_congr _ h1]
        unfold colorMarg finE
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hsite_sq : ∀ v : V,
          finNormSq (Ω G L) (fun σ => wExt v (σ v)) =
            ∑ c ∈ L v, colorMarg G L v c * (wExt v c) ^ 2 := by
        intro v
        have h1 : ∀ σ ∈ Ω G L,
            wExt v (σ v) * wExt v (σ v) =
              ∑ c ∈ L v, (if σ v = c then (1 : ℝ) else 0) * (wExt v c) ^ 2 := by
          intro σ hσ
          have hv : σ v ∈ L v := ((mem_Ω_iff G L σ).mp hσ).1 v
          simp [hv, sq]
        unfold finNormSq finInner
        rw [finE_congr _ h1]
        unfold colorMarg finE
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hpair_exp : ∀ u v : V,
          finE (Ω G L) (fun σ => wExt u (σ u) * wExt v (σ v)) =
            ∑ a ∈ L u, ∑ b ∈ L v, colorJointMarg G L u a v b * (wExt u a * wExt v b) := by
        intro u v
        have h1 : ∀ σ ∈ Ω G L,
            wExt u (σ u) * wExt v (σ v) =
              ∑ a ∈ L u, ∑ b ∈ L v,
                (if σ u = a ∧ σ v = b then (1 : ℝ) else 0) * (wExt u a * wExt v b) := by
          intro σ hσ
          have hu : σ u ∈ L u := ((mem_Ω_iff G L σ).mp hσ).1 u
          have hv : σ v ∈ L v := ((mem_Ω_iff G L σ).mp hσ).1 v
          have h2 : ∀ a ∈ L u,
              ∑ b ∈ L v, (if σ u = a ∧ σ v = b then (1 : ℝ) else 0) * (wExt u a * wExt v b) =
                if σ u = a then wExt u a * wExt v (σ v) else 0 := by
            intro a _
            by_cases ha : σ u = a
            · simp [ha, hv]
            · simp [ha]
          rw [Finset.sum_congr rfl h2]
          simp [hu]
        rw [finE_congr _ h1]
        unfold colorJointMarg finE
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      -- Expand Var(f_w) = ∑_v Var(w_{v, σ_v}) + w^T (D_μ Ψ_μ) w.
      let Svar : ℝ := ∑ v : V, finVar (Ω G L) (fun σ => wExt v (σ v))
      let Qinf : ℝ := ∑ x : ColorSite L, ∑ y : ColorSite L,
        w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y
      have hQinf_eq :
          Qinf = ∑ u : V, ∑ v : V,
            if u = v then (0 : ℝ)
            else ∑ a ∈ L u, ∑ b ∈ L v,
              wExt u a * (colorJointMarg G L u a v b - colorMarg G L u a * colorMarg G L v b) *
                wExt v b := by
        dsimp only [Qinf]
        have hinner_y : ∀ x : ColorSite L,
            ∑ y : ColorSite L, w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y =
            ∑ v : V, ∑ b ∈ L v,
              if x.1.1 = v then (0 : ℝ)
              else wExt x.1.1 x.1.2 *
                (colorJointMarg G L x.1.1 x.1.2 v b -
                  colorMarg G L x.1.1 x.1.2 * colorMarg G L v b) * wExt v b := by
          intro x
          have h1 : ∀ y : ColorSite L,
              w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y =
              (fun v b => if x.1.1 = v then (0 : ℝ)
                else wExt x.1.1 x.1.2 *
                  (colorJointMarg G L x.1.1 x.1.2 v b -
                    colorMarg G L x.1.1 x.1.2 * colorMarg G L v b) * wExt v b) y.1.1 y.1.2 := by
            intro y
            dsimp only [multiInfMatrix, wExt]
            simp only [x.2, y.2, ↓reduceDIte]
            split_ifs
            · ring
            · have hx := (hpos x).ne'
              field_simp [hx]
          rw [Finset.sum_congr rfl fun y _ => h1 y]
          exact sum_colorSite_eq L (fun v b => if x.1.1 = v then (0 : ℝ)
            else wExt x.1.1 x.1.2 *
              (colorJointMarg G L x.1.1 x.1.2 v b -
                colorMarg G L x.1.1 x.1.2 * colorMarg G L v b) * wExt v b)
        rw [Finset.sum_congr rfl fun x _ => hinner_y x]
        rw [sum_colorSite_eq L (fun u a => ∑ v : V, ∑ b ∈ L v,
          if u = v then (0 : ℝ)
          else wExt u a * (colorJointMarg G L u a v b - colorMarg G L u a * colorMarg G L v b) *
            wExt v b)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      have hVar_fw : finVar (Ω G L) fw = Svar + Qinf := by
        rw [finVar_eq_sub_sq _ hΩ]
        have hEf : finE (Ω G L) fw = ∑ v : V, finE (Ω G L) (fun σ => wExt v (σ v)) := by
          unfold fw finE
          rw [Finset.sum_comm, Finset.sum_div]
        have hNf : finNormSq (Ω G L) fw =
            ∑ u : V, ∑ v : V, finE (Ω G L) (fun σ => wExt u (σ u) * wExt v (σ v)) := by
          unfold finNormSq finInner fw finE
          have h1 : ∀ σ : V → C, (∑ u : V, wExt u (σ u)) * (∑ v : V, wExt v (σ v)) =
              ∑ u : V, ∑ v : V, wExt u (σ u) * wExt v (σ v) := by
            intro σ
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
          simp_rw [h1]
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm, Finset.sum_div]
        have hEf2 : (finE (Ω G L) fw) ^ 2 =
            ∑ u : V, ∑ v : V,
              finE (Ω G L) (fun σ => wExt u (σ u)) * finE (Ω G L) (fun σ => wExt v (σ v)) := by
          rw [hEf, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
        rw [hNf, hEf2, ← Finset.sum_sub_distrib]
        have hcov :
            ∑ u : V, ((∑ v : V, finE (Ω G L) (fun σ => wExt u (σ u) * wExt v (σ v))) -
              ∑ v : V, finE (Ω G L) (fun σ => wExt u (σ u)) *
                finE (Ω G L) (fun σ => wExt v (σ v))) =
            ∑ u : V, ∑ v : V,
              (finE (Ω G L) (fun σ => wExt u (σ u) * wExt v (σ v)) -
                finE (Ω G L) (fun σ => wExt u (σ u)) * finE (Ω G L) (fun σ => wExt v (σ v))) :=
          Finset.sum_congr rfl fun u _ => (Finset.sum_sub_distrib _ _).symm
        rw [hcov, hQinf_eq]
        have hSvar_mat : Svar = ∑ u : V, ∑ v : V,
            if u = v then finVar (Ω G L) (fun σ => wExt u (σ u)) else 0 := by
          dsimp only [Svar]
          refine Finset.sum_congr rfl fun u _ => by simp
        rw [hSvar_mat, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, add_zero]
          rw [finVar_eq_sub_sq _ hΩ]
          unfold finNormSq finInner
          ring
        · simp only [huv, ↓reduceIte, zero_add]
          rw [hpair_exp u v, hsite_mean u, hsite_mean v]
          rw [Finset.sum_mul]
          have h2 : ∑ a ∈ L u, (colorMarg G L u a * wExt u a) *
              ∑ b ∈ L v, colorMarg G L v b * wExt v b =
              ∑ a ∈ L u, ∑ b ∈ L v,
                (colorMarg G L u a * wExt u a) * (colorMarg G L v b * wExt v b) :=
            Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
          rw [h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
      -- Dirichlet form upper bound: ⟨f_w, L_G f_w⟩ ≤ Svar.
      have hDir_le : finInner (Ω G L) fw (Lop G L fw) ≤ Svar := by
        rw [finInner_Lop_eq_sum_normSq]
        refine Finset.sum_le_sum fun v _ => ?_
        have hQv_eq : ∀ σ ∈ Ω G L,
            Qv G L v fw σ = Qv G L v (fun τ => wExt v (τ v)) σ := by
          intro σ hσ
          unfold Qv Pv fw availCard
          have hsum_avail :
              ∑ c ∈ avail G L σ v, ∑ u : V, wExt u ((recolor σ v c) u) =
              ∑ u : V, ∑ c ∈ avail G L σ v, wExt u ((recolor σ v c) u) := Finset.sum_comm
          rw [hsum_avail, Finset.sum_div, ← Finset.sum_sub_distrib]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          have her :
              ∑ u ∈ Finset.univ.erase v,
                (wExt u (σ u) - (∑ c ∈ avail G L σ v, wExt u ((recolor σ v c) u)) /
                  ((avail G L σ v).card : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            have hcongr : ∑ c ∈ avail G L σ v, wExt u ((recolor σ v c) u) =
                ∑ _c ∈ avail G L σ v, wExt u (σ u) :=
              Finset.sum_congr rfl fun c _ => by simp [recolor, huv]
            have hne : ((avail G L σ v).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne, sub_self]
          rw [her, add_zero]
        have hnorm_eq : finNormSq (Ω G L) (Qv G L v fw) =
            finNormSq (Ω G L) (Qv G L v (fun τ => wExt v (τ v))) := by
          unfold finNormSq
          exact finInner_congr _ hQv_eq hQv_eq
        rw [hnorm_eq]
        exact finNormSq_Qv_le_finVar v (fun τ => wExt v (τ v))
      -- Bound Svar ≤ ∑ x, μ(x) w(x)².
      have hSvar_le : Svar ≤ ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2 := by
        have hrhs : ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2 =
            ∑ v : V, ∑ c ∈ L v, colorMarg G L v c * (wExt v c) ^ 2 := by
          have h1 : ∀ x : ColorSite L,
              colorMarg G L x.1.1 x.1.2 * (w x) ^ 2 =
              (fun v c => colorMarg G L v c * (wExt v c) ^ 2) x.1.1 x.1.2 := by
            intro x; simp [wExt, x.2]
          rw [Finset.sum_congr rfl fun x _ => h1 x]
          exact sum_colorSite_eq L (fun v c => colorMarg G L v c * (wExt v c) ^ 2)
        rw [hrhs]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [finVar_eq_sub_sq _ hΩ, hsite_sq v]
        linarith [sq_nonneg (finE (Ω G L) (fun σ => wExt v (σ v)))]
      -- Combine Poincaré inequality on f_w with κ ≤ 1.
      have hpoinc := hgap fw
      rw [hVar_fw] at hpoinc
      have hstep : κ * (Svar + Qinf) ≤ Svar := hpoinc.trans hDir_le
      have hQ_le : Qinf ≤ (1 / κ - 1) * Svar := by
        have h1 : κ * Qinf ≤ (1 - κ) * Svar := by linarith
        have h2 : (1 - κ) / κ = 1 / κ - 1 := by field_simp [hκ.ne']
        rw [← h2, div_mul_eq_mul_div, le_div_iff₀ hκ]
        linarith
      have hcoeff_nn : 0 ≤ 1 / κ - 1 := by
        rw [sub_nonneg, le_div_iff₀ hκ, one_mul]
        exact hκ1
      exact hQ_le.trans (mul_le_mul_of_nonneg_left hSvar_le hcoeff_nn)
  -- Symmetrized real quadratic form bound: u^T S u ≤ (1/κ - 1) ‖u‖².
  have hSymmQuad : ∀ u : ColorSite L → ℝ,
      ∑ x : ColorSite L, ∑ y : ColorSite L, u x * multiInfSymm G L x y * u y ≤
        (1 / κ - 1) * ∑ x : ColorSite L, (u x) ^ 2 := by
    intro u
    let w : ColorSite L → ℝ := fun x => u x / Real.sqrt (colorMarg G L x.1.1 x.1.2)
    have h1 := hQuad w
    have hlhs :
        ∑ x : ColorSite L, ∑ y : ColorSite L,
          w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y =
        ∑ x : ColorSite L, ∑ y : ColorSite L, u x * multiInfSymm G L x y * u y := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [w, multiInfSymm]
      have hsx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
      have hsy : Real.sqrt (colorMarg G L y.1.1 y.1.2) ≠ 0 := (Real.sqrt_pos.mpr (hpos y)).ne'
      have hsqx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ^ 2 = colorMarg G L x.1.1 x.1.2 :=
        Real.sq_sqrt (hpos x).le
      field_simp [hsx, hsy]
      rw [hsqx]
    have hrhs :
        ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2 =
        ∑ x : ColorSite L, (u x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [w]
      have hsx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
      have hsqx : Real.sqrt (colorMarg G L x.1.1 x.1.2) ^ 2 = colorMarg G L x.1.1 x.1.2 :=
        Real.sq_sqrt (hpos x).le
      rw [div_pow, hsqx]
      field_simp [(hpos x).ne']
    rwa [hlhs, hrhs] at h1
  -- Complex eigenvalue bound (implies real eigenvalue bound too!).
  have hComplex : ∀ (μ_ev : ℂ) (v : ColorSite L → ℂ), v ≠ 0 →
      ((multiInfMatrix G L).map Complex.ofReal).mulVec v = μ_ev • v →
      μ_ev.im = 0 ∧ μ_ev.re ≤ 1 / κ - 1 := by
    intro μ_ev v hv heig
    let u : ColorSite L → ℂ := fun x => (Real.sqrt (colorMarg G L x.1.1 x.1.2) : ℂ) * v x
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      funext x
      have hx0 : u x = 0 := congrFun h0 x
      have hsx : (Real.sqrt (colorMarg G L x.1.1 x.1.2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos x)).ne'
      exact (mul_eq_zero.mp hx0).resolve_left hsx
    have hu_eig : ((multiInfSymm G L).map Complex.ofReal).mulVec u = μ_ev • u := by
      funext x
      have hx_eig : ∑ y : ColorSite L, (multiInfMatrix G L x y : ℂ) * v y = μ_ev * v x := by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun heig x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ y : ColorSite L,
          (multiInfSymm G L x y : ℂ) * u y =
            (Real.sqrt (colorMarg G L x.1.1 x.1.2) : ℂ) * ((multiInfMatrix G L x y : ℂ) * v y) := by
        intro y
        dsimp only [multiInfSymm, u]
        have hsy : (Real.sqrt (colorMarg G L y.1.1 y.1.2) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos y)).ne'
        push_cast
        field_simp [hsy]
      rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, hx_eig]
      dsimp only [u]
      ring
    let N : ℝ := ∑ x : ColorSite L, Complex.normSq (u x)
    have hN_pos : 0 < N := by
      have hex : ∃ x : ColorSite L, u x ≠ 0 := by
        by_contra hall
        exact hu_ne (funext fun x => by_contra fun hx => hall ⟨x, hx⟩)
      obtain ⟨x₀, hx₀⟩ := hex
      have h1 : 0 < Complex.normSq (u x₀) := Complex.normSq_pos.mpr hx₀
      have h2 : Complex.normSq (u x₀) ≤ N :=
        Finset.single_le_sum (f := fun x => Complex.normSq (u x))
          (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ x₀)
      linarith
    let I : ℂ := ∑ x : ColorSite L, star (u x) * (((multiInfSymm G L).map Complex.ofReal).mulVec u x)
    have hI_eig : I = μ_ev * (N : ℂ) := by
      dsimp only [I, N]
      rw [hu_eig]
      have h1 : ∀ x : ColorSite L, star (u x) * ((μ_ev • u) x) =
          μ_ev * (Complex.normSq (u x) : ℂ) := by
        intro x
        simp only [Pi.smul_apply, smul_eq_mul]
        have hnorm : star (u x) * u x = (Complex.normSq (u x) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        calc
          star (u x) * (μ_ev * u x) = μ_ev * (star (u x) * u x) := by ring
          _ = μ_ev * (Complex.normSq (u x) : ℂ) := by rw [hnorm]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Complex.ofReal_sum]
    have hI_expand : I = ∑ x : ColorSite L, ∑ y : ColorSite L,
        (multiInfSymm G L x y : ℂ) * (star (u x) * u y) := by
      dsimp only [I]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hI_im : I.im = 0 := by
      rw [hI_expand, Complex.im_sum]
      have h1 : ∀ x : ColorSite L,
          (∑ y : ColorSite L, (multiInfSymm G L x y : ℂ) * (star (u x) * u y)).im =
          ∑ y : ColorSite L,
            multiInfSymm G L x y * ((u x).re * (u y).im - (u x).im * (u y).re) := by
        intro x
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [Finset.sum_congr rfl fun x _ => h1 x]
      have hneg :
          ∑ x : ColorSite L, ∑ y : ColorSite L,
            multiInfSymm G L x y * ((u x).re * (u y).im - (u x).im * (u y).re) =
          -(∑ x : ColorSite L, ∑ y : ColorSite L,
            multiInfSymm G L x y * ((u x).re * (u y).im - (u x).im * (u y).re)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hSxy : multiInfSymm G L x y = multiInfSymm G L y x := by
          simpa [Matrix.IsSymm] using congrFun (congrFun hSymm y) x
        rw [hSxy]
        ring
      linarith
    have hI_re : I.re ≤ (1 / κ - 1) * N := by
      rw [hI_expand, Complex.re_sum]
      have h1 : ∀ x : ColorSite L,
          (∑ y : ColorSite L, (multiInfSymm G L x y : ℂ) * (star (u x) * u y)).re =
          ∑ y : ColorSite L,
            ((u x).re * multiInfSymm G L x y * (u y).re +
              (u x).im * multiInfSymm G L x y * (u y).im) := by
        intro x
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [Finset.sum_congr rfl fun x _ => h1 x]
      simp_rw [Finset.sum_add_distrib]
      have hre := hSymmQuad (fun x => (u x).re)
      have him := hSymmQuad (fun x => (u x).im)
      have hN_eq : N = (∑ x : ColorSite L, ((u x).re) ^ 2) + ∑ x : ColorSite L, ((u x).im) ^ 2 := by
        dsimp only [N]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Complex.normSq_apply]; ring
      rw [hN_eq]
      linarith
    have hI_im_eq : I.im = μ_ev.im * N := by
      rw [hI_eig]; simp
    have hI_re_eq : I.re = μ_ev.re * N := by
      rw [hI_eig]; simp
    constructor
    · nlinarith
    · nlinarith
  refine ⟨hSymm, hQuad, fun lam v hv heig => ?_, hComplex⟩
  have hvC : (fun x => (v x : ℂ)) ≠ 0 := by
    intro h0
    apply hv
    funext x
    exact Complex.ofReal_eq_zero.mp (congrFun h0 x)
  have heigC : ((multiInfMatrix G L).map Complex.ofReal).mulVec (fun x => (v x : ℂ)) =
      (lam : ℂ) • (fun x => (v x : ℂ)) := by
    funext x
    have hx := congrFun heig x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact_mod_cast hx
  simpa using (hComplex (lam : ℂ) (fun x => (v x : ℂ)) hvC heigC).2

end MarginalsAndSpectralIndependence

/-! ### Section 5: Remark 5.1 — Extremality of `ζ = 7` -/

section RemarkExtremality

/-- **Remark 5.1 (Algebraic boundary at `ζ = 7`)**: exact square-plus-remainder identity
for the affine weight endpoint comparison. -/
theorem remark_extremality_zeta (ζ x₀ : ℝ) :
    2 * (1 + ζ) - ζ * (1 - x₀) * (1 + ζ * x₀) =
      (ζ * x₀ - (ζ - 1) / 2) ^ 2 + (7 - ζ) * (ζ + 1) / 4 := by
  ring

/-- **Remark 5.1 (Strict negativity for `ζ > 7`)**: at `x₀ = (ζ - 1) / (2ζ)`, the endpoint
comparison quantity becomes strictly negative whenever `ζ > 7`. -/
theorem remark_extremality_neg {ζ : ℝ} (hζ : 7 < ζ) :
    2 * (1 + ζ) - ζ * (1 - (ζ - 1) / (2 * ζ)) * (1 + ζ * ((ζ - 1) / (2 * ζ))) < 0 := by
  rw [remark_extremality_zeta]
  have hζ0 : ζ ≠ 0 := by linarith
  have hsq : ζ * ((ζ - 1) / (2 * ζ)) - (ζ - 1) / 2 = 0 := by
    field_simp [hζ0]
    ring
  rw [hsq]
  nlinarith

end RemarkExtremality

end ColoringFiveQuarters
