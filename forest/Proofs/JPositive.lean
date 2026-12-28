import Targets.Mixing
import Bridge.Archive
import Proofs.JRates
import Proofs.Transport

/-! J_positive from the graphwise lower bound of §15. The upper bound and the
slow lower bound at q = Δ + 1 with Δ ≤ 2/ε come from the archived chains. All
constants are chosen from ε before any graph parameter. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.JPos

variable {n q : ℕ}

/-! ### The upper bound -/

theorem nlog_nonneg {δ : ℝ} (hn : 1 ≤ n) (h0 : 0 < δ) (h1 : δ ≤ 1/4) : 0 ≤ nlog n δ :=
  (nlog_pos hn h0 h1).le

theorem mixes_of_fast (G : Graph n) (hn : 1 ≤ n) {β η δ r R : ℝ} (hβ : 0 ≤ β)
    (hf : Rising.Low.Fast G q β η r) (hr : 0 < r) (hR : r + 2 ≤ R)
    (h0 : 0 < δ) (h1 : δ ≤ 1/4) :
    mixesBy (pottsWeight G q β) (pairStep G q β η) δ (R * nlog n δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm : Forest.Archive.MatchingTV G q β η := fun δ t =>
    Transport.near_iff (Equiv.refl _) (fun _ _ => Iff.rfl) hβ δ t
  obtain ⟨t, ht, hb⟩ := Forest.Archive.transfer G hm hf hr h0 (by linarith)
  exact ⟨t, ht, hb.trans (mul_le_mul_of_nonneg_right hR (nlog_nonneg hn h0 h1))⟩

theorem upper_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ n Δ q : ℕ, Δ < n → ∀ β η δ : ℝ, surplus ε Δ q β → 0 ≤ η → η ≤ 1 →
      0 < rate Δ q β η → 0 < δ → δ ≤ 1/4 → J_upper n Δ q β η δ C := by
  obtain ⟨M, hM, hslack⟩ := Rising.Low.slack ε hε
  let T := Finset.range (⌈1/ε⌉₊ + 2)
  let A := ∑ k ∈ T, Rising.Low.hotCost k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => (Rising.Low.hotCost_pos k).le
  let L := (1 + ε) / ε
  have hL : 0 < L := by positivity
  refine ⟨2 * (M + 2) + (A + A * L) + 4, by positivity, ?_⟩
  intro n Δ q hn β η δ hs hη hη1 hr h0 h1 G hG
  have hn1 : 1 ≤ n := by omega
  have hsG := surplus_mono hε hG hs
  refine ⟨mass_pos hε hsG, ?_⟩
  obtain ⟨hq2, hβ, hβ1, -⟩ := id hs
  have hr2 : rate Δ q β η ≤ 2 := rate_le_two hβ1 hη1
  rw [mul_div_right_comm]
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  by_cases ha : q = degMax G + 1 ∧ ε * degMax G ≤ 1
  · obtain ⟨hq, hd⟩ := ha
    have hqT : q ∈ T := by
      have h : (degMax G : ℝ) ≤ 1/ε := by rw [le_div_iff₀ hε]; linarith
      have h' : degMax G ≤ ⌈1/ε⌉₊ := by exact_mod_cast h.trans (Nat.le_ceil _)
      exact Finset.mem_range.mpr (by omega)
    have hAq : Rising.Low.hotCost q ≤ A :=
      Finset.single_le_sum (f := Rising.Low.hotCost)
        (fun k _ => (Rising.Low.hotCost_pos k).le) hqT
    have hcost := Rising.Low.hotCost_pos q
    have hdeg : G.maxDegree + 1 ≤ q := by rw [← Forest.Archive.degree_eq]; exact hq.ge
    by_cases hqΔ : q = Δ + 1
    · -- the rate is exactly β + η
      have hrate : rate Δ q β η = β + η := if_pos hqΔ
      rw [hrate] at hr hr2 ⊢
      refine mixes_of_fast G hn1 hβ (Rising.Low.upper hβ hβ1 hη hη1 hr hdeg)
        (div_pos hcost hr) ?_ h0 h1
      rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
      have : 0 ≤ A * L := by positivity
      linarith
    · -- the degree of G is smaller than Δ and β is bounded below
      have hrate : rate Δ q β η = 1 := if_neg hqΔ
      rw [hrate, div_one]
      have hlow := cold_low hε hs (by omega : q ≤ Δ)
      have hp : 0 < β + η := by
        have : 0 < ε / (1 + ε) := by positivity
        linarith
      refine mixes_of_fast G hn1 hβ (Rising.Low.upper hβ hβ1 hη hη1 hp hdeg)
        (div_pos hcost hp) ?_ h0 h1
      have hle : Rising.Low.hotCost q / (β + η) ≤ A * L := by
        rw [div_le_iff₀ hp]
        have hLb : 1 ≤ L * (β + η) := by
          have h2 : L * (ε / (1 + ε)) = 1 := by unfold L; field_simp
          have h3 := mul_le_mul_of_nonneg_left (hlow.trans (le_add_of_nonneg_right hη)) hL.le
          linarith
        calc _ ≤ A * 1 := by linarith
          _ ≤ A * (L * (β + η)) := mul_le_mul_of_nonneg_left hLb hA
          _ = _ := by ring
      linarith
  · have hall : Thermal.Allowed ε G.maxDegree q β := by
      rw [← Forest.Archive.degree_eq]
      exact (Forest.Archive.allowed_iff ε _ q β).mp ⟨hsG, ha⟩
    refine mixes_of_fast G hn1 hβ (hslack _ G q β η hall hη hη1) hM ?_ h0 h1
    rw [le_div_iff₀ hr]
    have h2 := mul_le_mul_of_nonneg_left hr2 (by linarith : 0 ≤ M + 2)
    have : 0 ≤ A * L := by positivity
    linarith

/-! ### The clique union in both representations -/

/-- The copy index and the position in the copy, then the isolated sites. -/
def cliqueEquiv (q n : ℕ) : Rising.Low.Nodes q n ≃ Fin n :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin (n % q)))).trans finSumFinEquiv).trans
    (finCongr (Nat.div_add_mod' n q))

theorem cliqueEquiv_inl (q n : ℕ) (c : Fin (n/q)) (u : Fin q) :
    (cliqueEquiv q n (Sum.inl (c, u))).val = u.val + q * c.val := by
  simp [cliqueEquiv, finProdFinEquiv]

theorem cliqueEquiv_inr (q n : ℕ) (j : Fin (n % q)) :
    (cliqueEquiv q n (Sum.inr j)).val = n / q * q + j.val := by
  simp [cliqueEquiv]

theorem cliqueEquiv_adj {Δ : ℕ} (n : ℕ) (a b : Rising.Low.Nodes (Δ+1) n) :
    (Rising.Low.cliques (Δ+1) n).Adj a b ↔
      (cliqueUnion n Δ).Adj (cliqueEquiv (Δ+1) n a) (cliqueEquiv (Δ+1) n b) := by
  have hp : 0 < Δ + 1 := Nat.succ_pos Δ
  have hl (c : Fin (n/(Δ+1))) (u : Fin (Δ+1)) :
      (cliqueEquiv (Δ+1) n (Sum.inl (c, u))).val / (Δ+1) = c.val := by
    rw [cliqueEquiv_inl, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt u.isLt, Nat.zero_add]
  have hr (j : Fin (n % (Δ+1))) :
      (cliqueEquiv (Δ+1) n (Sum.inr j)).val / (Δ+1) = n / (Δ+1) := by
    rw [cliqueEquiv_inr, Nat.mul_comm, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (j.isLt.trans (Nat.mod_lt _ hp)), Nat.add_zero]
  rcases a with ⟨c, u⟩ | j
  · rcases b with ⟨d, v⟩ | k
    · change (c = d ∧ u ≠ v) ↔ _ ∧ _ ∧ _
      rw [hl, hl, (cliqueEquiv (Δ+1) n).injective.ne_iff]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨by simpa using h, rfl, c.isLt⟩
      · rintro ⟨h1, h2, -⟩
        obtain rfl := Fin.ext h2
        exact ⟨rfl, by simpa using h1⟩
    · change False ↔ _ ∧ _ ∧ _
      rw [hl, hr]
      exact iff_of_false id fun h => (h.2.1 ▸ c.isLt).ne rfl
  · rcases b with ⟨d, v⟩ | k
    · change False ↔ _ ∧ _ ∧ _
      rw [hr]
      exact iff_of_false id fun h => h.2.2.ne rfl
    · change False ↔ _ ∧ _ ∧ _
      rw [hr]
      exact iff_of_false id fun h => h.2.2.ne rfl

/-! ### The lower bound -/

theorem lower_bound (hlow : Forest.GraphwiseLower) (ε : ℝ) (hε : 0 < ε) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n Δ q : ℕ, n₀ ≤ n → Δ < n → ∀ β η δ : ℝ,
      surplus ε Δ q β → 0 ≤ η → η ≤ 1 → 0 < rate Δ q β η → 0 < δ → δ ≤ 1/4 →
      needsTime (pottsWeight (cliqueUnion n Δ) q β) (pairStep (cliqueUnion n Δ) q β η) δ
        (c * nlog n δ / rate Δ q β η) := by
  obtain ⟨c₁, n₁, hc₁, h₁⟩ := hlow ε hε
  -- the largest exceptional palette
  let Q := 1 + 2/ε
  have hQ : 0 < Q := by positivity
  let b := ε / (2 * (1 + ε))
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  let c := min (c₁ * b) (1 / (20 * Q^2))
  refine ⟨c, max n₁ (Rising.Low.minimum (⌈Q⌉₊)), lt_min (by positivity) (by positivity), ?_⟩
  intro n Δ q hn₀ hn β η δ hs hη hη1 hr h0 h1
  have hn1 : 1 ≤ n := by omega
  have hN := nlog_pos hn1 h0 h1
  obtain ⟨hq2, hβ, hβ1, -⟩ := id hs
  -- the generic bound on the clique union
  have hgen : needsTime (pottsWeight (cliqueUnion n Δ) q β)
      (pairStep (cliqueUnion n Δ) q β η) δ (c₁ * nlog n δ) := by
    rw [pairStep_eq]
    exact ((h₁ n q ((le_max_left _ _).trans hn₀) hn1 (cliqueUnion n Δ) δ h0 h1).2 β
      (surplus_mono hε (clique_degree n Δ) hs)).2 _
      (law_legal _ hn1 clique_regular hη hη1)
  -- it suffices whenever the rate is bounded below
  have hbig (h : b ≤ rate Δ q β η) : needsTime (pottsWeight (cliqueUnion n Δ) q β)
      (pairStep (cliqueUnion n Δ) q β η) δ (c * nlog n δ / rate Δ q β η) := by
    intro t ht
    refine le_trans ?_ (hgen t ht)
    rw [div_le_iff₀ hr]
    have h2 : c ≤ c₁ * rate Δ q β η :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hc₁.le)
    calc c * nlog n δ ≤ (c₁ * rate Δ q β η) * nlog n δ :=
          mul_le_mul_of_nonneg_right h2 hN.le
      _ = _ := by ring
  by_cases hqΔ : q = Δ + 1
  swap
  · exact hbig (by rw [show rate Δ q β η = 1 from if_neg hqΔ]; exact hb1)
  have hrate : rate Δ q β η = β + η := if_pos hqΔ
  rcases lt_or_ge 2 (ε * Δ) with hΔ | hΔ
  · refine hbig ?_
    rw [hrate]
    subst hqΔ
    exact (cold_one hε hs hΔ).trans (le_add_of_nonneg_right hη)
  -- the slow case: frozen cliques
  subst hqΔ
  rw [hrate] at hr ⊢
  have hQ' : ((Δ + 1 : ℕ) : ℝ) ≤ Q := by
    have : (Δ : ℝ) ≤ 2/ε := by rw [le_div_iff₀ hε]; linarith
    push_cast
    unfold Q
    linarith
  have hmin : Rising.Low.minimum (Δ + 1) ≤ n := by
    refine le_trans ?_ ((le_max_right _ _).trans hn₀)
    have : Δ + 1 ≤ ⌈Q⌉₊ := by exact_mod_cast hQ'.trans (Nat.le_ceil _)
    unfold Rising.Low.minimum
    gcongr
  intro t ht
  have ht' := (Transport.near_iff (cliqueEquiv (Δ+1) n) (cliqueEquiv_adj n) hβ δ t).mp ht
  have hl := Rising.Low.lower hq2 hmin hβ hβ1 hη hη1 hr h0 h1 ht'
  refine le_trans ?_ hl
  have hq0 : (0:ℝ) < ((Δ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hr (by positivity)]
  have hc : c * (20 * ((Δ + 1 : ℕ) : ℝ)^2) ≤ 1 := by
    have h2 : c ≤ 1 / (20 * Q^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have hc0 : 0 ≤ c := (lt_min (by positivity) (by positivity)).le
    refine le_trans ?_ h2
    gcongr
  calc c * nlog n δ * (20 * ((Δ + 1 : ℕ) : ℝ)^2 * (β + η))
      = (c * (20 * ((Δ + 1 : ℕ) : ℝ)^2)) * (nlog n δ * (β + η)) := by ring
    _ ≤ 1 * (nlog n δ * (β + η)) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hN.le hr.le)
    _ = _ := by unfold nlog; ring

/-- Theorem J at positive rate, given the graphwise lower bound of §15. -/
theorem of_lower : Forest.GraphwiseLower → Forest.J_positive := by
  intro hlow ε hε
  obtain ⟨C, hC, hup⟩ := upper_bound ε hε
  obtain ⟨c, n₀, hc, hlo⟩ := lower_bound hlow ε hε
  refine ⟨c, C, n₀, hc, hC, ?_⟩
  intro n Δ q hn₀ hn β η δ hs hη hη1 hr h0 h1
  have hU := hup n Δ q hn β η δ hs hη hη1 hr h0 h1
  refine ⟨hU, clique_degree n Δ, ?_⟩
  obtain ⟨-, t, ht, -⟩ := hU (cliqueUnion n Δ) (clique_degree n Δ)
  exact ⟨t, ht, hlo n Δ q hn₀ hn β η δ hs hη hη1 hr h0 h1 t ht.1⟩

end Forest.JPos
