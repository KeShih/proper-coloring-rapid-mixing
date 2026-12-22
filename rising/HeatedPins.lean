import Potts.Mixing.HeatBath

/-!
# Heating when some interactions terminate at pins

Specialize the round proof in Potts.Mixing.Localization and the limit
argument in Potts.Mixing.Schedule. A lower bound b is required only
between free vertices. The minimum c over all interactions determines
how fine a grid suffices, and disappears in the limiting estimate.
-/
open Finset ColoringFiveQuarters Filter Topology
namespace Potts.Loc
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
section Step

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ}
  {b h t : ℝ} {A : V → Finset ℕ} {β : Sym2 V → ℝ}

/-- On active edges the current factor is `(1 - p) ×` the heated factor. -/
theorem free_insp (hF : InFamily G L B h t A β) (hB : ∀ e ∈ freeEdges G L A, b ≤ B e ∧ B e ≤ 1)
    (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ∀ e ∈ activeEdges G L A B t,
      β e = (1 - inspP B β t h e) * heated B t h e ∧
        0 ≤ inspP B β t h e ∧ inspP B β t h e ≤ h / b := by
  intro e he
  have hfree := (mem_filter.1 he).1
  have hact := (mem_filter.1 he).2
  have hβ : β e = B e + t := by rw [hF.free e hfree]; exact min_eq_right hact.le
  have hBe := hB e hfree
  have hb1 : b ≤ 1 := hBe.1.trans hBe.2
  have hγb : b ≤ heated B t h e := le_min hb1 (by linarith)
  have hγ0 : 0 < heated B t h e := hb.trans_le hγb
  have hβγ : β e ≤ heated B t h e := by
    rw [hβ]; exact le_min hact.le (by linarith)
  have hγβ : heated B t h e - β e ≤ h := by
    rw [hβ]; have := min_le_right 1 (B e + t + h); unfold heated; linarith
  unfold inspP
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · rw [sub_nonneg, div_le_one hγ0]; exact hβγ
  · have : 1 - β e / heated B t h e = (heated B t h e - β e) / heated B t h e := by
      field_simp
    rw [this]
    calc (heated B t h e - β e) / heated B t h e ≤ h / heated B t h e :=
          div_le_div_of_nonneg_right hγβ hγ0.le
      _ ≤ h / b := div_le_div_of_nonneg_left hh hb hγb

lemma next_free {r : Finset (Sym2 V) × (V → ℕ)}
    (hr : r.1 ⊆ activeEdges G L A B t) :
    freeEdges G L (pinList A r.1 r.2) ⊆ freeEdges G L A := by
  obtain ⟨R, τ⟩ := r
  simp only at hr ⊢
  have hRfree : ∀ v ∈ endsSet R, A v = L v := fun v hv' => by
    obtain ⟨e, he, hve⟩ := mem_endsSet.1 hv'
    exact (mem_filter.1 (mem_filter.1 (hr he)).1).2 v (mem_ends.2 hve)
  intro e he
  obtain ⟨heG, hall⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨heG, fun v hve => ?_⟩
  by_cases hvR : v ∈ endsSet R
  · exact hRfree v hvR
  · have := hall v hve
    simp only [pinList, if_neg hvR] at this
    exact this

/-- At the final time all free edges are saturated. -/
theorem free_saturated (hF : InFamily G L B h t A β)
    {c : ℝ} (hB : ∀ e ∈ G.edgeFinset, c ≤ B e ∧ B e ≤ 1) (hc : 0 < c)
    (hf : ∀ e ∈ freeEdges G L A, b ≤ B e ∧ B e ≤ 1) (hh : 0 ≤ h) (ht : 1 - b ≤ t) :
    Saturated G L A β := by
  refine ⟨hF.lists, fun e he => ?_, fun e he => ?_⟩
  · rw [hF.free e he]
    exact min_eq_left (by linarith [(hf e he).1])
  · have hBe := hB e he
    by_cases hfree : e ∈ freeEdges G L A
    · rw [hF.free e hfree]
      exact lt_min one_pos (by linarith [(hf e hfree).1])
    · exact (lt_min one_pos (by linarith)).trans_le (hF.pin e he hfree).1

end Step

/-- The downward induction over the rounds. -/
theorem free_localization {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
    {B : Sym2 V → ℝ} {q : ℕ} (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hLne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    {c : ℝ} (hc : 0 < c) (hB : ∀ e ∈ G.edgeFinset, c ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    {N : ℕ} (hN : 0 < N)
    (hloss : ∀ j < N, loss G.edgeFinset.card (4 * ((q : ℝ) - 1)) b ((1 - b) / N) j ≤ 1) :
    ∀ j ≤ N, ∀ A β, InFamily G L B ((1 - b) / N) (j * ((1 - b) / N)) A β →
      (∀ e ∈ freeEdges G L A, b ≤ B e ∧ B e ≤ 1) →
      ∀ f : (V → ℕ) → ℝ,
        (∏ k ∈ Ico j N, (1 - loss G.edgeFinset.card (4 * ((q : ℝ) - 1)) b ((1 - b) / N) k)) *
            cvar (cube q) (pw G β A) f ∅ ≤
          ∑ i, cvar (cube q) (pw G β A) f (univ.erase i) := by
  set h := (1 - b) / N with hhdef
  set m := G.edgeFinset.card with hmdef
  set K := 4 * ((q : ℝ) - 1) with hKdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos (by linarith) hNpos
  have hNh : (N : ℝ) * h = 1 - b := by rw [hhdef]; field_simp
  have hK : 0 ≤ K := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [hKdef]; linarith
  suffices H : ∀ d j, j + d = N → ∀ A β, InFamily G L B h (j * h) A β →
      (∀ e ∈ freeEdges G L A, b ≤ B e ∧ B e ≤ 1) →
      ∀ f : (V → ℕ) → ℝ, (∏ k ∈ Ico j N, (1 - loss m K b h k)) *
        cvar (cube q) (pw G β A) f ∅ ≤ ∑ i, cvar (cube q) (pw G β A) f (univ.erase i) by
    intro j hj
    exact H (N - j) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjN A β hF hf f
    have hjN' : j = N := by omega
    subst hjN'
    rw [Ico_self, prod_empty, one_mul]
    exact product_efron_stein hL hLne (free_saturated hF hB hc hf hh.le (by rw [hNh])) f
  | succ d ih =>
    intro j hjN A β hF hf f
    have hjlt : j < N := by omega
    have ht0 : (0 : ℝ) ≤ j * h := by positivity
    set E := activeEdges G L A B (j * h) with hEdef
    set p := inspP B β (j * h) h with hpdef
    set β' := boost E (heated B (j * h) h) β with hβ'def
    have hBd := hF.bounds (fun e he => (hB e he).2) hh.le ht0
    have hπ : ∀ x, 0 ≤ pw G β A x := pw_nonneg G
      (fun e he => (hc.trans_le (hB e he).1).le.trans (hBd e he).1) A
    have hπ' : ∀ x ∈ cube q, 0 ≤ pw G β A x := fun x _ => hπ x
    have hspec := free_insp hF hf hb hh.le ht0
    set pbar := min (h / b) 1 with hpbar
    have hp1 : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1 := fun e he => by
      obtain ⟨h1, h2, _⟩ := hspec e he
      refine ⟨h2, ?_⟩
      have hγ : 0 < heated B (j * h) h e := by
        have hBe := hf e (mem_filter.1 he).1
        exact lt_min one_pos (by linarith)
      have : 0 ≤ β e / heated B (j * h) h e :=
        div_nonneg ((hc.trans_le (hB e (mem_filter.1 (mem_filter.1 he).1).1).1).le.trans
          (hBd e (mem_filter.1 (mem_filter.1 he).1).1).1) hγ.le
      rw [hpdef]; unfold inspP; linarith
    have hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ pbar := fun e he =>
      ⟨(hp1 e he).1, le_min (hspec e he).2.2 (hp1 e he).2⟩
    have hpbar1 : 0 ≤ pbar ∧ pbar ≤ 1 :=
      ⟨le_min (div_nonneg hh.le hb.le) zero_le_one, min_le_right _ _⟩
    -- the edge bound with the rate of this round
    have hEsub : E ⊆ G.edgeFinset := fun e he => (mem_filter.1 (mem_filter.1 he).1).1
    have hEcard : (E.card : ℝ) ≤ m := by exact_mod_cast card_le_card hEsub
    have hV0 : 0 ≤ cvar (cube q) (pw G β A) f ∅ := cvar_nonneg _ _ _ _ hπ'
    have hcard := sum_edge_cvar_le_card hπ' E f
    have hC : ∑ e ∈ E, cvar (cube q) (pw G β A) (condE (cube q) (pw G β A) f (ends e)) ∅ ≤
        rate m K h j * cvar (cube q) (pw G β A) f ∅ := by
      have hm : ∑ e ∈ E, cvar (cube q) (pw G β A) (condE (cube q) (pw G β A) f (ends e)) ∅ ≤
          m * cvar (cube q) (pw G β A) f ∅ :=
        hcard.trans (mul_le_mul_of_nonneg_right hEcard hV0)
      unfold rate
      split_ifs with hj0
      · exact hm
      · have hjpos : (0 : ℝ) < j * h := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj0) hh
        have hproj := sum_edge_cvar_le_proj hL hc hB hspare hh hjpos hF f
        rw [min_mul_of_nonneg _ _ hV0]
        exact le_min hm (by simpa [hKdef] using hproj)
    have hround := round_loss (G := G) hq hp hpbar1 hπ f hC
    -- compare the loss with the bound of the round
    have hratenn := rate_nonneg m hK hh.le j
    have hloss_cmp : (1 - loss m K b h j) * cvar (cube q) (pw G β A) f ∅ ≤
        (1 - (pbar * rate m K h j + (E.card.choose 2 : ℝ) * pbar ^ 2)) *
          cvar (cube q) (pw G β A) f ∅ := by
      refine mul_le_mul_of_nonneg_right ?_ hV0
      have h1 : pbar * rate m K h j ≤ h / b * rate m K h j :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hratenn
      have h2 : (E.card.choose 2 : ℝ) ≤ (m.choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (card_le_card hEsub)
      have h3 : pbar ^ 2 ≤ (h / b) ^ 2 :=
        pow_le_pow_left₀ hpbar1.1 (min_le_left _ _) 2
      have h4 : (E.card.choose 2 : ℝ) * pbar ^ 2 ≤ (m.choose 2 : ℝ) * (h / b) ^ 2 :=
        mul_le_mul h2 h3 (sq_nonneg _) (Nat.cast_nonneg _)
      unfold loss
      linarith
    -- every report gives a law of the next time
    have hprod_nn : 0 ≤ ∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k) :=
      prod_nonneg fun k hk => by
        have := hloss k (mem_Ico.1 hk).2
        linarith
    have hper : ∀ r ∈ reports q E, (∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
        cvar (cube q) (reportW G p E (pw G β A) r) f ∅ ≤
          ∑ i, cvar (cube q) (reportW G p E (pw G β A) r) f (univ.erase i) := by
      intro r hr
      have hrE : r.1 ⊆ E := mem_powerset.1 (mem_product.1 hr).1
      have heq : reportW G p E (pw G β A) r =
          fun x => reportC G p E A r * pw G β' (pinList A r.1 r.2) x :=
        funext fun x => reportW_eq (fun e he => (hspec e he).1) A hrE x
      rw [heq]
      simp only [cvar_smul]
      by_cases hc : reportC G p E A r = 0
      · simp [hc]
      · have hV : ValidReport G A r := by
          by_contra hV
          exact hc (by unfold reportC; rw [if_neg hV])
        have hF' := hF.step hh.le ht0 hrE hV
        have hF'' : InFamily G L B h (((j + 1 : ℕ) : ℝ) * h) (pinList A r.1 r.2) β' := by
          have : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
          rw [this]; exact hF'
        have hih := ih (j + 1) (by omega) _ _ hF'' (fun e he => hf e (next_free hrE he)) f
        have hc0 : 0 ≤ reportC G p E A r := reportC_nonneg hp1 A hrE
        rw [← mul_sum]
        calc (∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
              (reportC G p E A r * cvar (cube q) (pw G β' (pinList A r.1 r.2)) f ∅)
            = reportC G p E A r * ((∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
              cvar (cube q) (pw G β' (pinList A r.1 r.2)) f ∅) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hih hc0
    have hsum := fun i : V => sum_report_cvar_le (G := G) hq hp1 hπ f (univ.erase i)
    calc (∏ k ∈ Ico j N, (1 - loss m K b h k)) * cvar (cube q) (pw G β A) f ∅
        = (∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
            ((1 - loss m K b h j) * cvar (cube q) (pw G β A) f ∅) := by
          rw [prod_eq_prod_Ico_succ_bot hjlt]; ring
      _ ≤ (∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
            ∑ r ∈ reports q E, cvar (cube q) (reportW G p E (pw G β A) r) f ∅ :=
          mul_le_mul_of_nonneg_left (hloss_cmp.trans hround) hprod_nn
      _ = ∑ r ∈ reports q E, (∏ k ∈ Ico (j + 1) N, (1 - loss m K b h k)) *
            cvar (cube q) (reportW G p E (pw G β A) r) f ∅ := by rw [mul_sum]
      _ ≤ ∑ r ∈ reports q E, ∑ i, cvar (cube q) (reportW G p E (pw G β A) r) f (univ.erase i) :=
          sum_le_sum hper
      _ = ∑ i, ∑ r ∈ reports q E, cvar (cube q) (reportW G p E (pw G β A) r) f (univ.erase i) :=
          sum_comm
      _ ≤ ∑ i, cvar (cube q) (pw G β A) f (univ.erase i) := sum_le_sum fun i _ => hsum i

/-- Passing to the limit in the number of rounds. -/
theorem fine_schedule (m : ℕ) {K b T : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hT : 0 < T)
    {P Q : ℝ} (hQ : 0 ≤ Q) {η : ℝ} (hη : 0 < η)
    (hPQ : ∀ N : ℕ, 0 < N → T / N ≤ η → (∀ j < N, loss m K b (T / N) j ≤ 1 / 2) →
      (∏ j ∈ range N, (1 - loss m K b (T / N) j)) * P ≤ Q) :
    P ≤ Real.exp (K / b * (1 + logPos (m * T / K))) * Q := by
  set I := K / b * (1 + logPos (m * T / K)) with hI
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (mul_nonneg (Real.exp_pos _).le hQ)
  set M2 : ℝ := (m.choose 2 : ℝ) with hM2def
  have hM2 : 0 ≤ M2 := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hI0 : 0 ≤ I := mul_nonneg (div_nonneg hK hb.le) (by linarith [logPos_nonneg (m * T / K)])
  set c₀ : ℝ := m / b + M2 * T / b ^ 2 + (m + M2) / b * (I + m + M2 * T / b) with hc₀
  set h₀ : ℝ := min b (b / (2 * (m + M2 + 1))) with hh₀def
  have hh₀ : 0 < h₀ := lt_min hb (div_pos hb (by positivity))
  have key : ∀ N : ℕ, 0 < N → T / N ≤ min h₀ η → P ≤ Real.exp (I + c₀ * (T / N)) * Q := by
    intro N hN hmesh
    have hhN := hmesh.trans (min_le_left _ _)
    set h := T / N with hhdef
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hh : 0 < h := div_pos hT hNpos
    have hNh : (N : ℝ) * h = T := by rw [hhdef]; field_simp
    have hhb0 : h ≤ b := hhN.trans (min_le_left _ _)
    have hhb : h / b ≤ 1 := (div_le_one hb).2 hhb0
    have hx0 : 0 ≤ h / b := div_nonneg hh.le hb.le
    have hhb' : h / b * (m + M2) ≤ 1 / 2 := by
      have h1 : h ≤ b / (2 * (m + M2 + 1)) := hhN.trans (min_le_right _ _)
      have h2 : h / b ≤ 1 / (2 * (m + M2 + 1)) := by
        rw [div_le_iff₀ hb]; rw [le_div_iff₀ (by positivity)] at h1
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
      have h3 : 1 / (2 * (m + M2 + 1)) * (m + M2) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc h / b * (m + M2) ≤ 1 / (2 * (m + M2 + 1)) * (m + M2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ 1 / 2 := h3
    have hloss_le : ∀ j, loss m K b h j ≤ h / b * (m + M2) := by
      intro j
      unfold loss
      have h1 := rate_le m K h j
      have h2 : (h / b) ^ 2 ≤ h / b := by nlinarith
      have h3 : h / b * rate m K h j ≤ h / b * m := mul_le_mul_of_nonneg_left h1 hx0
      have h4 : M2 * (h / b) ^ 2 ≤ M2 * (h / b) := mul_le_mul_of_nonneg_left h2 hM2
      nlinarith
    have hloss_nn : ∀ j, 0 ≤ loss m K b h j := fun j => by
      unfold loss
      have := rate_nonneg m hK hh.le j
      positivity
    have hsmall : ∀ j < N, loss m K b h j ≤ 1 / 2 := fun j _ => (hloss_le j).trans hhb'
    have hprod := hPQ N hN (hmesh.trans (min_le_right _ _)) hsmall
    have hsum : ∑ j ∈ range N, loss m K b h j ≤ I + h * (m / b + M2 * T / b ^ 2) := by
      have hr := sum_rate_le m hK hh N
      rw [hNh] at hr
      unfold loss
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have e0 : ∑ j ∈ range N, h / b * rate m K h j =
          1 / b * ∑ j ∈ range N, h * rate m K h j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [e0]
      have e1 : (N : ℝ) * (M2 * (h / b) ^ 2) = h * (M2 * T / b ^ 2) := by
        rw [← hNh]; field_simp
      have e2 : 1 / b * (h * m + K * (1 + logPos (m * T / K))) = I + h * (m / b) := by
        rw [hI]; field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / b)
      rw [e1]
      have e3 : h * (m / b + M2 * T / b ^ 2) = h * (m / b) + h * (M2 * T / b ^ 2) := by ring
      linarith
    have hsq : ∑ j ∈ range N, loss m K b h j ^ 2 ≤
        h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) := by
      calc ∑ j ∈ range N, loss m K b h j ^ 2
          ≤ ∑ j ∈ range N, h / b * (m + M2) * loss m K b h j :=
            sum_le_sum fun j _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hloss_le j) (hloss_nn j)
        _ = h / b * (m + M2) * ∑ j ∈ range N, loss m K b h j := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hA : h * (m / b + M2 * T / b ^ 2) ≤ m + M2 * T / b := by
      have h1 : h * (m / b + M2 * T / b ^ 2) ≤ b * (m / b + M2 * T / b ^ 2) :=
        mul_le_mul_of_nonneg_right hhb0 (by positivity)
      have h2 : b * (m / b + M2 * T / b ^ 2) = m + M2 * T / b := by field_simp
      linarith
    have hB : h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) ≤
        h * ((m + M2) / b * (I + m + M2 * T / b)) := by
      have h1 : h / b * (m + M2) * (I + h * (m / b + M2 * T / b ^ 2)) ≤
          h / b * (m + M2) * (I + (m + M2 * T / b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : h / b * (m + M2) * (I + (m + M2 * T / b)) =
          h * ((m + M2) / b * (I + m + M2 * T / b)) := by ring
      linarith
    have htot : ∑ j ∈ range N, (loss m K b h j + loss m K b h j ^ 2) ≤ I + c₀ * h := by
      rw [sum_add_distrib]
      have e : c₀ * h = h * (m / b + M2 * T / b ^ 2) +
          h * ((m + M2) / b * (I + m + M2 * T / b)) := by rw [hc₀]; ring
      linarith
    have hexp : Real.exp (-(I + c₀ * h)) ≤ ∏ j ∈ range N, (1 - loss m K b h j) := by
      calc Real.exp (-(I + c₀ * h))
          ≤ Real.exp (-(∑ j ∈ range N, (loss m K b h j + loss m K b h j ^ 2))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ∏ j ∈ range N, Real.exp (-(loss m K b h j + loss m K b h j ^ 2)) := by
            rw [← sum_neg_distrib, Real.exp_sum]
        _ ≤ ∏ j ∈ range N, (1 - loss m K b h j) :=
            prod_le_prod (fun j _ => (Real.exp_pos _).le)
              (fun j hj => one_sub_ge_exp (hloss_nn j) (hsmall j (mem_range.1 hj)))
    have h5 : Real.exp (-(I + c₀ * h)) * P ≤ Q :=
      (mul_le_mul_of_nonneg_right hexp hP.le).trans hprod
    have he : Real.exp (I + c₀ * h) * Real.exp (-(I + c₀ * h)) = 1 := by
      rw [← Real.exp_add]; simp
    calc P = Real.exp (I + c₀ * h) * (Real.exp (-(I + c₀ * h)) * P) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (I + c₀ * h) * Q := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
  have ht : Tendsto (fun N : ℕ => Real.exp (I + c₀ * (T / N)) * Q) atTop
      (𝓝 (Real.exp I * Q)) := by
    have h1 : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat T
    have h2 : Tendsto (fun N : ℕ => I + c₀ * (T / N)) atTop (𝓝 (I + c₀ * 0)) :=
      (h1.const_mul c₀).const_add I
    rw [mul_zero, add_zero] at h2
    exact ((Real.continuous_exp.tendsto I).comp h2).mul_const Q
  have hev : ∀ᶠ N : ℕ in atTop, P ≤ Real.exp (I + c₀ * (T / N)) * Q := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / min h₀ η)
    refine Filter.eventually_atTop.2 ⟨N₀ + 1, fun N hN => key N (by omega) ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hNpos]
    have h1 : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    rw [div_lt_iff₀ (lt_min hh₀ hη)] at hN₀
    nlinarith
  exact ge_of_tendsto ht hev

end

end Potts.Loc
