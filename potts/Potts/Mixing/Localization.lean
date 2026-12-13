import Potts.Mixing.RoundLoss
import Potts.Mixing.ProductES
import Potts.Mixing.Schedule

/-! # Finite-round localization with linear heating

Input: lists `L v ⊆ range q`, factors `B e ∈ [b, 1]` on the edges of `G`
with `Σ_{e ∋ v} (1 - B e) ≤ |L v|`, and `N` rounds of length
`h = (1 - b) / N`. In the round starting at time `t = j h` every active edge
`e` is inspected with probability `1 - β e / min 1 (B e + t + h) ≤ h / b`,
which moves its factor from `B e + t` to `min 1 (B e + t + h)`.

By downward induction on `j` (no multi-round probability space is used):
for every law `π` of the family at time `j h`,
`Var_π f · Π_{k ≥ j} (1 - b_k) ≤ Σ_i E_π Var_π(f | X_{-i})` (unnormalized),
where `b_k = (h/b) C_k + C(m,2) (h/b)²`, `C_0 = m` and
`C_k = min(m, 4 (q - 1) / (k h))`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Target factor of an edge at the end of the round starting at time `t`. -/
def heated (B : Sym2 V → ℝ) (t h : ℝ) : Sym2 V → ℝ := fun e => min 1 (B e + t + h)

/-- Inspection probability of an active edge in the round starting at time `t`. -/
def inspP (B β : Sym2 V → ℝ) (t h : ℝ) : Sym2 V → ℝ := fun e => 1 - β e / heated B t h e

section Step

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ}
  {b h t : ℝ} {A : V → Finset ℕ} {β : Sym2 V → ℝ}

/-- On active edges the current factor is `(1 - p) ×` the heated factor. -/
theorem inspP_spec (hF : InFamily G L B h t A β) (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ∀ e ∈ activeEdges G L A B t,
      β e = (1 - inspP B β t h e) * heated B t h e ∧
        0 ≤ inspP B β t h e ∧ inspP B β t h e ≤ h / b := by
  intro e he
  have hfree := (mem_filter.1 he).1
  have hact := (mem_filter.1 he).2
  have heG : e ∈ G.edgeFinset := (mem_filter.1 hfree).1
  have hβ : β e = B e + t := by rw [hF.free e hfree]; exact min_eq_right hact.le
  have hBe := hB e heG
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

/-- The posterior of a valid report lies in the family at the next time. -/
theorem InFamily.step (hF : InFamily G L B h t A β) (hh : 0 ≤ h) (ht : 0 ≤ t) {r : Finset (Sym2 V) × (V → ℕ)}
    (hr : r.1 ⊆ activeEdges G L A B t) (hv : ValidReport G A r) :
    InFamily G L B h (t + h) (pinList A r.1 r.2)
      (boost (activeEdges G L A B t) (heated B t h) β) := by
  obtain ⟨R, τ⟩ := r
  simp only at hr hv ⊢
  set E := activeEdges G L A B t with hEdef
  have hRfree : ∀ v ∈ endsSet R, A v = L v := fun v hv' => by
    obtain ⟨e, he, hve⟩ := mem_endsSet.1 hv'
    exact (mem_filter.1 (mem_filter.1 (hr he)).1).2 v (mem_ends.2 hve)
  have hfree_sub : ∀ e ∈ freeEdges G L (pinList A R τ), e ∈ freeEdges G L A := by
    intro e he
    obtain ⟨heG, hall⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨heG, fun v hve => ?_⟩
    by_cases hvR : v ∈ endsSet R
    · exact hRfree v hvR
    · have := hall v hve
      simp only [pinList, if_neg hvR] at this
      exact this
  have hsat : ∀ e ∈ freeEdges G L A, e ∉ E → β e = 1 ∧ min 1 (B e + (t + h)) = 1 := by
    intro e hf hE
    have hna : ¬ B e + t < 1 := fun h' => hE (mem_filter.2 ⟨hf, h'⟩)
    push Not at hna
    rw [hF.free e hf]
    exact ⟨min_eq_left hna, min_eq_left (by linarith)⟩
  refine ⟨fun v => ?_, fun e he => ?_, fun e heG he => ?_⟩
  · by_cases hvR : v ∈ endsSet R
    · right
      refine ⟨τ v, ?_, ?_⟩
      · rw [← hRfree v hvR]; exact hv.2.1 v hvR
      · simp [pinList, hvR]
    · simp only [pinList, if_neg hvR]
      exact hF.lists v
  · have hf := hfree_sub e he
    simp only [boost]
    split_ifs with hE
    · simp only [heated]; ring_nf
    · rw [(hsat e hf hE).1, (hsat e hf hE).2]
  · simp only [boost]
    split_ifs with hE
    · simp only [heated]
      refine ⟨min_le_min le_rfl (by linarith), le_of_eq (by ring_nf)⟩
    · by_cases hf : e ∈ freeEdges G L A
      · rw [(hsat e hf hE).1, (hsat e hf hE).2]
        exact ⟨min_le_left _ _, le_rfl⟩
      · obtain ⟨h1, h2⟩ := hF.pin e heG hf
        exact ⟨h1, h2.trans (min_le_min le_rfl (by linarith))⟩

/-- At the final time all free edges are saturated. -/
theorem InFamily.saturated (hF : InFamily G L B h t A β)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1) (hb : 0 < b) (hh : 0 ≤ h) (ht : 1 - b ≤ t) :
    Saturated G L A β := by
  refine ⟨hF.lists, fun e he => ?_, fun e he => ?_⟩
  · rw [hF.free e he]
    exact min_eq_left (by linarith [(hB e (mem_filter.1 he).1).1])
  · have hBe := hB e he
    by_cases hf : e ∈ freeEdges G L A
    · rw [hF.free e hf]
      exact lt_min one_pos (by linarith)
    · exact (lt_min one_pos (by linarith)).trans_le (hF.pin e he hf).1

end Step

/-- The downward induction over the rounds. -/
theorem localization {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
    {B : Sym2 V → ℝ} {q : ℕ} (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hLne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    {N : ℕ} (hN : 0 < N)
    (hloss : ∀ j < N, loss G.edgeFinset.card (4 * ((q : ℝ) - 1)) b ((1 - b) / N) j ≤ 1) :
    ∀ j ≤ N, ∀ A β, InFamily G L B ((1 - b) / N) (j * ((1 - b) / N)) A β →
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
      ∀ f : (V → ℕ) → ℝ, (∏ k ∈ Ico j N, (1 - loss m K b h k)) *
        cvar (cube q) (pw G β A) f ∅ ≤ ∑ i, cvar (cube q) (pw G β A) f (univ.erase i) by
    intro j hj
    exact H (N - j) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjN A β hF f
    have hjN' : j = N := by omega
    subst hjN'
    rw [Ico_self, prod_empty, one_mul]
    exact product_efron_stein hL hLne (hF.saturated hB hb hh.le (by rw [hNh])) f
  | succ d ih =>
    intro j hjN A β hF f
    have hjlt : j < N := by omega
    have ht0 : (0 : ℝ) ≤ j * h := by positivity
    set E := activeEdges G L A B (j * h) with hEdef
    set p := inspP B β (j * h) h with hpdef
    set β' := boost E (heated B (j * h) h) β with hβ'def
    have hBd := hF.bounds (fun e he => (hB e he).2) hh.le ht0
    have hπ : ∀ x, 0 ≤ pw G β A x := pw_nonneg G
      (fun e he => (hb.trans_le (hB e he).1).le.trans (hBd e he).1) A
    have hπ' : ∀ x ∈ cube q, 0 ≤ pw G β A x := fun x _ => hπ x
    have hspec := inspP_spec hF hB hb hh.le ht0
    set pbar := min (h / b) 1 with hpbar
    have hp1 : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1 := fun e he => by
      obtain ⟨h1, h2, _⟩ := hspec e he
      refine ⟨h2, ?_⟩
      have hγ : 0 < heated B (j * h) h e := by
        have hBe := hB e (mem_filter.1 (mem_filter.1 he).1).1
        exact lt_min one_pos (by linarith)
      have : 0 ≤ β e / heated B (j * h) h e :=
        div_nonneg ((hb.trans_le (hB e (mem_filter.1 (mem_filter.1 he).1).1).1).le.trans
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
        have hproj := sum_edge_cvar_le_proj hL hb hB hspare hh hjpos hF f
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
        have hih := ih (j + 1) (by omega) _ _ hF'' f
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

/-- The input law is the family member at time zero. -/
theorem inFamily_zero (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    {B : Sym2 V → ℝ} (hB : ∀ e ∈ G.edgeFinset, B e ≤ 1) (h : ℝ) :
    InFamily G L B h 0 L B := by
  refine ⟨fun v => Or.inl rfl, fun e he => ?_, fun e heG he => ?_⟩
  · rw [add_zero, min_eq_right (hB e (mem_filter.1 he).1)]
  · exact absurd (mem_filter.2 ⟨heG, fun v _ => rfl⟩) he

end

end Potts.Loc
