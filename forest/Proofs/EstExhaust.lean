import Proofs.EstCost
import Proofs.EstIdeal
import Proofs.EstStage

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-!
# Est: expected bits per step and the batch cap (Lemmas `count:bits`, `count:partial`)

One step of the sampler reads, in expectation over a uniform tape, at most `9 + 2r` bits from any
state (`cost_step`): the holding coin, the two labels (`r` bits each), and, for the chosen pair of
labels, a blank flag (≤ 2 bits) and an orientation bit for every remainder site displaying one of
the two labels, and an edge flag (≤ 2 bits) for every remainder edge displaying both.  Averaged over
the two labels, the expected numbers of such sites and edges are at most `2h/2^r ≤ 2` and
`2h²/4^r ≤ 2` (the label list has distinct entries and `h ≤ 2^r`).  Summing along the batch
(`cost_oneBatch`) gives `L·J·t·(9 + 2r)`, and Markov's inequality (`fail_le_cost`) bounds the
probability that the batch runs out of its `cap = 12·L·J·t·(9 + 2r)` bits by `1/12`
(`chance_exhaust_le`).
-/

/-! ### Small helpers. -/

theorem ex_sum_map_const {α : Type} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast
    ring

theorem ex_sum_div {ι : Type} (I : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ I, f i) / a = ∑ i ∈ I, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The weighted sum against the coin. -/
theorem ex_coin_sum (g : Bool → ℝ) :
    ∑ a ∈ FDist.coin.supp, FDist.coin.w a * g a = (g true + g false) / 2 := by
  change ∑ a ∈ (Finset.univ : Finset Bool), (1 / 2 : ℝ) * g a = _
  rw [Fintype.sum_bool]
  ring

/-- The weighted sum against the uniform law on `[0, 2^k)`. -/
theorem ex_unif_sum (k : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ (FDist.unif k).supp, (FDist.unif k).w a * g a
      = ∑ a ∈ Finset.range (2 ^ k), g a / 2 ^ k := by
  change ∑ a ∈ Finset.range (2 ^ k), (if a < 2 ^ k then (1:ℝ) / 2 ^ k else 0) * g a = _
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [if_pos ha]
  ring

/-! ### The labels are distinct. -/

theorem ex_labels_nodup (s : Estimator.Setup) : s.labels.Nodup := by
  change (s.names.sort (· ≤ ·) ++ (s.remainder.sort (· ≤ ·)).map s.blank).Nodup
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, List.Nodup.map ?_ (Finset.sort_nodup _ _), ?_⟩
  · intro i j hij
    unfold Estimator.Setup.blank at hij
    exact Fin.ext (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_sort] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    have h1 : id a ≤ s.names.sup id := Finset.le_sup ha
    unfold Estimator.Setup.blank at hab
    simp only [id] at h1
    omega

/-- Indicator that an optional label equals `v`. -/
def ex_ι (o : Option ℕ) (v : ℕ) : ℝ := if o = some v then 1 else 0

theorem ex_ι_nonneg (o : Option ℕ) (v : ℕ) : 0 ≤ ex_ι o v := by
  unfold ex_ι
  split_ifs <;> norm_num

/-- At most one index carries a given label. -/
theorem ex_sum_ι_le (s : Estimator.Setup) (T v : ℕ) :
    ∑ a ∈ Finset.range T, ex_ι s.labels[a]? v ≤ 1 := by
  unfold ex_ι
  rw [Finset.sum_boole]
  have h : ((Finset.range T).filter (fun a => s.labels[a]? = some v)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hlt : a < s.labels.length := (List.getElem?_eq_some_iff.mp ha.2).1
    exact (List.getElem?_inj hlt (ex_labels_nodup s)).mp (ha.2.trans hb.2.symm)
  exact_mod_cast h

/-! ### One refresh. -/

/-- The edges that need a flag: remainder edges displaying both selected labels. -/
def ex_E (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : Finset (Fin s.g.n × Fin s.g.n) :=
  (onSet s.g.activeEdges (s.eligible x c d)).filter fun e => x e.1 ≠ x e.2

/-- Bits charged to a refresh with labels `c`, `d`. -/
def ex_rc (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : ℝ :=
  if c = d then 0 else 3 * ((s.eligible x c d).card : ℝ) + 2 * ((ex_E s x c d).card : ℝ)

theorem ex_rc_nonneg (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) : 0 ≤ ex_rc s x c d := by
  unfold ex_rc
  split_ifs
  · exact le_refl 0
  · positivity

theorem ex_cost_refresh (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) (c d : ℕ) (N : ℕ) : costN N (s.refresh γ x c d) ≤ ex_rc s x c d := by
  rw [id_refresh_eq]
  unfold ex_rc
  by_cases hcd : c = d
  · rw [if_pos hcd, if_pos hcd, cost_pure]
  rw [if_neg hcd, if_neg hcd]
  have hY : (((s.eligible x c d).sort (· ≤ ·)).length : ℝ) = ((s.eligible x c d).card : ℝ) := by
    rw [Finset.length_sort]
  have hE : ((((onSet s.g.activeEdges (s.eligible x c d)).filter fun e => x e.1 ≠ x e.2).sort
      (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j)).length : ℝ) = ((ex_E s x c d).card : ℝ) := by
    rw [Finset.length_sort]
    rfl
  have hYn : (0 : ℝ) ≤ ((s.eligible x c d).card : ℝ) := Nat.cast_nonneg _
  have hEn : (0 : ℝ) ≤ ((ex_E s x c d).card : ℝ) := Nat.cast_nonneg _
  refine (cost_bind_le (seq_select _ _ fun _ => do_seq_ite _ (seq_pure true) (seq_flag _))
    (2 * ((ex_E s x c d).card : ℝ) + ((s.eligible x c d).card : ℝ)) (by positivity)
    (fun en N' => ?_) N).trans ?_
  · refine (cost_bind_le (seq_select _ _ fun _ => seq_flag _)
      ((s.eligible x c d).card : ℝ) hYn (fun im N'' => ?_) N').trans ?_
    · rw [cost_map]
      refine (cost_select _ _ (fun _ => seq_toss) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        (fun _ _ N₃ => cost_toss N₃) N'').trans (le_of_eq ?_)
      rw [ex_sum_map_const, hY, mul_one]
    · have h2 : costN N' (select (((onSet s.g.activeEdges (s.eligible x c d)).filter
            fun e => x e.1 ≠ x e.2).sort (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j))
            (fun e => flag (1 - γ e.1 e.2))) ≤ 2 * ((ex_E s x c d).card : ℝ) := by
        refine (cost_select _ _ (fun _ => seq_flag _) (fun _ => (2 : ℝ)) (fun _ => zero_le_two)
          (fun _ _ N₃ => cost_flag N₃ _) N').trans (le_of_eq ?_)
        rw [ex_sum_map_const, hE, mul_comm]
      linarith
  · have h1 := cost_select ((s.eligible x c d).sort (· ≤ ·))
      (fun i => if x i = s.blank i then pure true else flag s.blankWeight)
      (fun _ => do_seq_ite _ (seq_pure true) (seq_flag _)) (fun _ => (2 : ℝ))
      (fun _ => zero_le_two) (fun i _ N₃ => ?_) N
    · rw [ex_sum_map_const, hY] at h1
      linarith
    · rw [cost_ite]
      split_ifs
      · rw [cost_pure]
        norm_num
      · exact cost_flag N₃ _

/-! ### Averaging over the two labels. -/

/-- Bits charged to a refresh with optional labels. -/
def ex_m (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (o₁ o₂ : Option ℕ) : ℝ :=
  match o₁, o₂ with
  | some c, some d => ex_rc s x c d
  | _, _ => 0

theorem ex_m_nonneg (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (o₁ o₂ : Option ℕ) :
    0 ≤ ex_m s x o₁ o₂ := by
  rcases o₁ with _ | c <;> rcases o₂ with _ | d
  · exact le_refl 0
  · exact le_refl 0
  · exact le_refl 0
  · exact ex_rc_nonneg s x c d

theorem ex_cost_match (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)
    (x : Fin s.g.n → ℕ) (a b N : ℕ) :
    costN N (match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x) ≤ ex_m s x s.labels[a]? s.labels[b]? := by
  rcases s.labels[a]? with _ | c <;> rcases s.labels[b]? with _ | d
  · exact le_of_eq (cost_pure N x)
  · exact le_of_eq (cost_pure N x)
  · exact le_of_eq (cost_pure N x)
  · exact ex_cost_refresh s γ x c d N

/-- A linear majorant of `ex_m`, separating the labels. -/
def ex_G (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (o₁ o₂ : Option ℕ) : ℝ :=
  3 * ∑ i ∈ s.remainder, (ex_ι o₁ (x i) + ex_ι o₂ (x i)) +
  2 * ∑ e ∈ s.remainder ×ˢ s.remainder,
    (ex_ι o₁ (x e.1) * ex_ι o₂ (x e.2) + ex_ι o₂ (x e.1) * ex_ι o₁ (x e.2))

theorem ex_G_nonneg (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (o₁ o₂ : Option ℕ) :
    0 ≤ ex_G s x o₁ o₂ := by
  unfold ex_G
  have h1 : 0 ≤ ∑ i ∈ s.remainder, (ex_ι o₁ (x i) + ex_ι o₂ (x i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ex_ι_nonneg _ _) (ex_ι_nonneg _ _)
  have h2 : 0 ≤ ∑ e ∈ s.remainder ×ˢ s.remainder,
      (ex_ι o₁ (x e.1) * ex_ι o₂ (x e.2) + ex_ι o₂ (x e.1) * ex_ι o₁ (x e.2)) :=
    Finset.sum_nonneg fun e _ => add_nonneg
      (mul_nonneg (ex_ι_nonneg _ _) (ex_ι_nonneg _ _)) (mul_nonneg (ex_ι_nonneg _ _) (ex_ι_nonneg _ _))
  linarith

theorem ex_card_eligible_le (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) :
    ((s.eligible x c d).card : ℝ) ≤
      ∑ i ∈ s.remainder, (ex_ι (some c) (x i) + ex_ι (some d) (x i)) := by
  unfold Estimator.Setup.eligible
  rw [Finset.natCast_card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold ex_ι
  by_cases h1 : x i = c
  · rw [if_pos (Or.inl h1), if_pos (by rw [h1])]
    have := ex_ι_nonneg (some d) (x i)
    unfold ex_ι at this
    linarith
  · rw [if_neg (show ¬ (some c = some (x i)) from fun h => h1 (Option.some.inj h).symm)]
    by_cases h2 : x i = d
    · rw [if_pos (Or.inr h2), if_pos (by rw [h2])]
      norm_num
    · rw [if_neg (by tauto)]
      split_ifs <;> norm_num

theorem ex_card_E_le (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (c d : ℕ) :
    ((ex_E s x c d).card : ℝ) ≤ ∑ e ∈ s.remainder ×ˢ s.remainder,
      (ex_ι (some c) (x e.1) * ex_ι (some d) (x e.2) + ex_ι (some d) (x e.1) * ex_ι (some c) (x e.2)) := by
  have hsub : ex_E s x c d ⊆ (s.remainder ×ˢ s.remainder).filter
      (fun e => (x e.1 = c ∧ x e.2 = d) ∨ (x e.1 = d ∧ x e.2 = c)) := by
    intro e he
    unfold ex_E onSet Estimator.Setup.eligible at he
    simp only [Finset.mem_filter] at he
    obtain ⟨⟨_, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, hne⟩ := he
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hne
  have hc : ((ex_E s x c d).card : ℝ) ≤ (((s.remainder ×ˢ s.remainder).filter
      (fun e => (x e.1 = c ∧ x e.2 = d) ∨ (x e.1 = d ∧ x e.2 = c))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hc.trans ?_
  rw [Finset.natCast_card_filter]
  refine Finset.sum_le_sum fun e _ => ?_
  have k1 := mul_nonneg (ex_ι_nonneg (some c) (x e.1)) (ex_ι_nonneg (some d) (x e.2))
  have k2 := mul_nonneg (ex_ι_nonneg (some d) (x e.1)) (ex_ι_nonneg (some c) (x e.2))
  by_cases hP : (x e.1 = c ∧ x e.2 = d) ∨ (x e.1 = d ∧ x e.2 = c)
  · rw [if_pos hP]
    rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : ex_ι (some c) (x e.1) * ex_ι (some d) (x e.2) = 1 := by
        unfold ex_ι
        rw [if_pos (by rw [h1]), if_pos (by rw [h2]), mul_one]
      linarith
    · have h3 : ex_ι (some d) (x e.1) * ex_ι (some c) (x e.2) = 1 := by
        unfold ex_ι
        rw [if_pos (by rw [h1]), if_pos (by rw [h2]), mul_one]
      linarith
  · rw [if_neg hP]
    linarith

theorem ex_m_le_G (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (o₁ o₂ : Option ℕ) :
    ex_m s x o₁ o₂ ≤ ex_G s x o₁ o₂ := by
  rcases o₁ with _ | c <;> rcases o₂ with _ | d
  · exact ex_G_nonneg s x _ _
  · exact ex_G_nonneg s x _ _
  · exact ex_G_nonneg s x _ _
  · change ex_rc s x c d ≤ _
    unfold ex_rc
    split_ifs
    · exact ex_G_nonneg s x _ _
    · unfold ex_G
      have := ex_card_eligible_le s x c d
      have := ex_card_E_le s x c d
      linarith

theorem ex_sum_pair1 (T : ℕ) (f : ℕ → ℝ) (hS : ∑ a ∈ Finset.range T, f a ≤ 1) :
    ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, (f a + f b) ≤ 2 * (T : ℝ) := by
  have e : ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, (f a + f b)
      = (T : ℝ) * (∑ a ∈ Finset.range T, f a) + (T : ℝ) * (∑ a ∈ Finset.range T, f a) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  rw [e]
  have := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  linarith

theorem ex_sum_pair2 (T : ℕ) (f g : ℕ → ℝ) (hf : ∑ a ∈ Finset.range T, f a ≤ 1)
    (hg : ∑ a ∈ Finset.range T, g a ≤ 1) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a) :
    ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, (f a * g b + f b * g a) ≤ 2 := by
  have e : ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, (f a * g b + f b * g a)
      = (∑ a ∈ Finset.range T, f a) * (∑ a ∈ Finset.range T, g a)
        + (∑ a ∈ Finset.range T, g a) * (∑ a ∈ Finset.range T, f a) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  have hF : 0 ≤ ∑ a ∈ Finset.range T, f a := Finset.sum_nonneg fun a _ => hf0 a
  have hG : 0 ≤ ∑ a ∈ Finset.range T, g a := Finset.sum_nonneg fun a _ => hg0 a
  have h1 := mul_le_one₀ hf hG hg
  have h2 := mul_le_one₀ hg hF hf
  linarith

theorem ex_sum_G_le (s : Estimator.Setup) (x : Fin s.g.n → ℕ) (T : ℕ) :
    ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ex_G s x s.labels[a]? s.labels[b]?
      ≤ 6 * (s.h : ℝ) * T + 4 * (s.h : ℝ) ^ 2 := by
  have hX : ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ i ∈ s.remainder,
      (ex_ι s.labels[a]? (x i) + ex_ι s.labels[b]? (x i)) ≤ 2 * (s.h : ℝ) * T := by
    rw [show (∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ i ∈ s.remainder,
        (ex_ι s.labels[a]? (x i) + ex_ι s.labels[b]? (x i)))
        = ∑ i ∈ s.remainder, ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T,
        (ex_ι s.labels[a]? (x i) + ex_ι s.labels[b]? (x i)) from
      (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm]
    calc _ ≤ ∑ i ∈ s.remainder, 2 * (T : ℝ) :=
          Finset.sum_le_sum fun i _ => ex_sum_pair1 T _ (ex_sum_ι_le s T (x i))
      _ = 2 * (s.h : ℝ) * T := by
          rw [Finset.sum_const, nsmul_eq_mul]
          unfold Estimator.Setup.h
          ring
  have hY : ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ e ∈ s.remainder ×ˢ s.remainder,
      (ex_ι s.labels[a]? (x e.1) * ex_ι s.labels[b]? (x e.2)
        + ex_ι s.labels[b]? (x e.1) * ex_ι s.labels[a]? (x e.2)) ≤ 2 * (s.h : ℝ) ^ 2 := by
    rw [show (∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ e ∈ s.remainder ×ˢ s.remainder,
        (ex_ι s.labels[a]? (x e.1) * ex_ι s.labels[b]? (x e.2)
          + ex_ι s.labels[b]? (x e.1) * ex_ι s.labels[a]? (x e.2)))
        = ∑ e ∈ s.remainder ×ˢ s.remainder, ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T,
        (ex_ι s.labels[a]? (x e.1) * ex_ι s.labels[b]? (x e.2)
          + ex_ι s.labels[b]? (x e.1) * ex_ι s.labels[a]? (x e.2)) from
      (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm]
    calc _ ≤ ∑ e ∈ s.remainder ×ˢ s.remainder, (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => ex_sum_pair2 T _ _ (ex_sum_ι_le s T (x e.1))
            (ex_sum_ι_le s T (x e.2)) (fun _ => ex_ι_nonneg _ _) (fun _ => ex_ι_nonneg _ _)
      _ = 2 * (s.h : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]
          unfold Estimator.Setup.h
          push_cast
          ring
  have e : ∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ex_G s x s.labels[a]? s.labels[b]?
      = 3 * (∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ i ∈ s.remainder,
          (ex_ι s.labels[a]? (x i) + ex_ι s.labels[b]? (x i)))
        + 2 * (∑ a ∈ Finset.range T, ∑ b ∈ Finset.range T, ∑ e ∈ s.remainder ×ˢ s.remainder,
          (ex_ι s.labels[a]? (x e.1) * ex_ι s.labels[b]? (x e.2)
            + ex_ι s.labels[b]? (x e.1) * ex_ι s.labels[a]? (x e.2))) := by
    unfold ex_G
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [e]
  linarith

/-- `h ≤ 2^r`, from `r = cLog (Q + h)`. -/
theorem ex_h_le (s : Estimator.Setup) : (s.h : ℝ) ≤ 2 ^ s.r := by
  rcases Nat.eq_zero_or_pos (s.g.Q + s.h) with h0 | hpos
  · have hh : s.h = 0 := by omega
    rw [hh, Nat.cast_zero]
    positivity
  · have hq : (0 : ℚ) < (s.g.Q : ℚ) + s.h := by exact_mod_cast hpos
    have h1 := st_le_two_pow_cLog _ hq
    have hQ : (0 : ℚ) ≤ s.g.Q := Nat.cast_nonneg _
    have h2 : (s.h : ℚ) ≤ 2 ^ s.r := by
      change (s.h : ℚ) ≤ 2 ^ Estimator.cLog ((s.g.Q : ℚ) + s.h)
      linarith
    exact_mod_cast h2

/-- Averaged over the two labels, a refresh reads at most `10` bits. -/
theorem ex_avg_le (s : Estimator.Setup) (x : Fin s.g.n → ℕ) :
    ∑ a ∈ Finset.range (2 ^ s.r), (s.r + ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]? / 2 ^ s.r) / 2 ^ s.r ≤ (s.r : ℝ) + 10 := by
  have hT : (0 : ℝ) < 2 ^ s.r := by positivity
  have hsum : ∑ a ∈ Finset.range (2 ^ s.r), ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]? ≤ 10 * ((2 : ℝ) ^ s.r) ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ex_m_le_G s x _ _).trans ?_
    refine (ex_sum_G_le s x (2 ^ s.r)).trans ?_
    have hh := ex_h_le s
    have hh0 : (0 : ℝ) ≤ s.h := Nat.cast_nonneg _
    push_cast
    nlinarith
  have e : ∑ a ∈ Finset.range (2 ^ s.r), (s.r + ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]? / 2 ^ s.r) / 2 ^ s.r
      = s.r + (∑ a ∈ Finset.range (2 ^ s.r), ∑ b ∈ Finset.range (2 ^ s.r),
          ex_m s x s.labels[a]? s.labels[b]?) / ((2 : ℝ) ^ s.r) ^ 2 := by
    rw [← ex_sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp only [← ex_sum_div]
    push_cast
    field_simp
  rw [e]
  have : (∑ a ∈ Finset.range (2 ^ s.r), ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]?) / ((2 : ℝ) ^ s.r) ^ 2 ≤ 10 := by
    rw [div_le_iff₀ (by positivity)]
    exact hsum
  linarith

/-! ### One step of the sampler (Lemma `count:bits`). -/

/-- The moving branch of a step: two labels and a refresh. -/
theorem ex_cost_move (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (N : ℕ) :
    costN N (bits s.r >>= fun a => bits s.r >>= fun b =>
        match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x) ≤ 2 * (s.r : ℝ) + 10 := by
  have hT : (0 : ℝ) < 2 ^ s.r := by positivity
  have hc1 : ∀ a : ℕ, 0 ≤ (s.r : ℝ) + ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]? / 2 ^ s.r := fun a =>
    add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun b _ => div_nonneg (ex_m_nonneg _ _ _ _) hT.le)
  refine (cost_bind (seq_bits s.r) (dom_bits s.r)
    (fun a : ℕ => (s.r : ℝ) + ∑ b ∈ Finset.range (2 ^ s.r),
      ex_m s x s.labels[a]? s.labels[b]? / 2 ^ s.r) hc1 (fun a _ N' => ?_) N).trans ?_
  · refine (cost_bind (seq_bits s.r) (dom_bits s.r)
      (fun b : ℕ => ex_m s x s.labels[a]? s.labels[b]?) (fun b => ex_m_nonneg _ _ _ _)
      (fun b _ N'' => ex_cost_match s γ x a b N'') N').trans ?_
    rw [ex_unif_sum]
    have := cost_bits N' s.r
    linarith
  · rw [ex_unif_sum]
    have h1 := cost_bits N s.r
    have h2 := ex_avg_le s x
    linarith

/-- Expected bits per step of the sampler, from any state. -/
theorem cost_step (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (x : Fin s.g.n → ℕ)
    (N : ℕ) : costN N (s.step γ x) ≤ 9 + 2 * s.r := by
  rw [id_step_eq]
  refine (cost_bind seq_toss dom_toss (fun move => if move then 2 * (s.r : ℝ) + 10 else 0)
    (fun move => by split_ifs <;> positivity) (fun move _ N' => ?_) N).trans ?_
  · cases move
    · rw [if_pos (show (!false) = true from rfl), if_neg Bool.false_ne_true, cost_pure]
    · rw [if_neg (show ¬ ((!true) = true) by decide), if_pos (show true = true from rfl)]
      exact ex_cost_move s γ x N'
  · rw [ex_coin_sum, if_pos (show true = true from rfl), if_neg Bool.false_ne_true]
    have h1 := cost_toss N
    have h2 : (0 : ℝ) ≤ s.r := Nat.cast_nonneg _
    linarith

/-! ### One batch and its cap (Lemma `count:partial`). -/

theorem ex_cost_sample (s : Estimator.Setup) (v : Fin s.g.n) (j N : ℕ) :
    costN N (s.sample v j) ≤ s.stepsPerSample * (9 + 2 * (s.r : ℝ)) := by
  rw [id_sample_eq]
  have h := cost_foldlM (List.range s.stepsPerSample) (fun x _ => s.step (s.schedule v j) x)
    (fun y _ => seq_step s _ y) (9 + 2 * (s.r : ℝ)) (by positivity)
    (fun y _ _ N' => cost_step s _ y N') s.blank N
  rwa [List.length_range] at h

theorem ex_cost_meanRatio (s : Estimator.Setup) (v : Fin s.g.n) (j N : ℕ) :
    costN N (s.meanRatio v j) ≤ s.J * (s.stepsPerSample * (9 + 2 * (s.r : ℝ))) := by
  rw [id_meanRatio_eq]
  refine (le_of_eq (cost_map _ _ N)).trans ?_
  have h := cost_mapM (List.range s.J)
    (fun _ => s.sample v j >>= fun x => pure (s.siteSum v (j+1) x / s.siteSum v j x))
    (fun _ => seq_bind (seq_sample s v j) fun _ => seq_pure _)
    (s.stepsPerSample * (9 + 2 * (s.r : ℝ))) (by positivity)
    (fun _ _ N' => (le_of_eq (cost_map _ _ N')).trans (ex_cost_sample s v j N')) N
  rwa [List.length_range] at h

theorem ex_cost_site (s : Estimator.Setup) (v : Fin s.g.n) (N : ℕ) :
    costN N ((List.range s.k).mapM (s.meanRatio v) >>= fun byStage => pure byStage.prod)
      ≤ s.k * (s.J * (s.stepsPerSample * (9 + 2 * (s.r : ℝ)))) := by
  refine (le_of_eq (cost_map _ _ N)).trans ?_
  have h := cost_mapM (List.range s.k) (s.meanRatio v) (fun j => seq_meanRatio s v j)
    (s.J * (s.stepsPerSample * (9 + 2 * (s.r : ℝ)))) (by positivity)
    (fun j _ N' => ex_cost_meanRatio s v j N') N
  rwa [List.length_range] at h

theorem cost_oneBatch (s : Estimator.Setup) (N : ℕ) :
    costN N s.oneBatch ≤ (s.L * s.J * s.stepsPerSample : ℕ) * (9 + 2 * (s.r : ℝ)) := by
  rw [id_oneBatch_eq]
  refine (le_of_eq (cost_map _ _ N)).trans ?_
  have h := cost_mapM (s.remainder.sort (· ≤ ·))
    (fun v => (List.range s.k).mapM (s.meanRatio v) >>= fun byStage => pure byStage.prod)
    (fun v => seq_bind (seq_mapM _ _ fun j => seq_meanRatio s v j) fun _ => seq_pure _)
    (s.k * (s.J * (s.stepsPerSample * (9 + 2 * (s.r : ℝ))))) (by positivity)
    (fun v _ N' => ex_cost_site s v N') N
  rw [Finset.length_sort] at h
  refine h.trans (le_of_eq ?_)
  unfold Estimator.Setup.L Estimator.Setup.h
  push_cast
  ring

/-- Markov for the batch cap. -/
theorem chance_exhaust_le (s : Estimator.Setup) (hcap : 0 < s.cap) :
    chance (fun v : Tape s.cap => s.oneBatch.run (List.ofFn v) = none) ≤ 1 / 12 := by
  have h1 := fail_le_cost s.cap s.oneBatch (seq_oneBatch s)
  have h2 := cost_oneBatch s s.cap
  have hcapR : (s.cap : ℝ) = 12 * ((s.L * s.J * s.stepsPerSample : ℕ) * (9 + 2 * (s.r : ℝ))) := by
    unfold Estimator.Setup.cap
    push_cast
    ring
  have hpos : (0 : ℝ) < s.cap := by exact_mod_cast hcap
  have h3 : (s.cap : ℝ) * chance (fun v : Tape s.cap => s.oneBatch.run (List.ofFn v) = none)
      ≤ (s.cap : ℝ) * (1 / 12) := by
    linarith
  exact le_of_mul_le_mul_left h3 hpos

/-! ### Positivity of the cap. -/

theorem ex_one_le_cLog (x : ℚ) (hx : 1 < x) : 1 ≤ Estimator.cLog x := by
  unfold Estimator.cLog
  rw [Nat.one_le_ceil_iff]
  have hx' : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  exact div_pos (Real.log_pos hx') (Real.log_pos (by norm_num))

theorem ex_one_le_k (s : Estimator.Setup) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) : 1 ≤ s.k := by
  have hbw := blankWeight_pos s hη0
  have hQR : (1 : ℚ) ≤ (s.g.Q : ℚ) := by exact_mod_cast hQ
  refine ex_one_le_cLog _ ?_
  have : 0 < (s.g.Q : ℚ) / s.blankWeight := div_pos (by linarith) hbw
  linarith

theorem ex_one_le_J (s : Estimator.Setup) (hh : 1 ≤ s.h) (hη0 : 0 < s.η) : 1 ≤ s.J := by
  have hacc : (0 : ℚ) < s.accuracy := by
    unfold Estimator.Setup.accuracy
    linarith
  have hh' : (0 : ℚ) < (s.h : ℚ) := by exact_mod_cast hh
  unfold Estimator.Setup.J
  rw [Nat.one_le_ceil_iff]
  exact div_pos (by linarith) (pow_pos hacc 2)

theorem ex_one_le_steps (s : Estimator.Setup) (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) :
    1 ≤ s.stepsPerSample := by
  have hbw := blankWeight_pos s hη0
  have hL : 1 ≤ s.L := Nat.mul_le_mul hh (ex_one_le_k s hQ hη0)
  have hJ := ex_one_le_J s hh hη0
  have hLq : (1 : ℚ) ≤ (s.L : ℚ) := by exact_mod_cast hL
  have hJq : (1 : ℚ) ≤ (s.J : ℚ) := by exact_mod_cast hJ
  have hψ : (2 : ℚ) / s.ψ = 48 * (s.L : ℚ) * (s.J : ℚ) := by
    unfold Estimator.Setup.ψ
    field_simp
    ring
  have hc : 1 ≤ Estimator.cLog (2 / s.ψ) := by
    refine ex_one_le_cLog _ ?_
    rw [hψ]
    nlinarith
  have hcq : (1 : ℚ) ≤ (Estimator.cLog (2 / s.ψ) : ℚ) := by exact_mod_cast hc
  unfold Estimator.Setup.stepsPerSample
  rw [Nat.one_le_ceil_iff]
  have h1 : (0 : ℚ) < 2 * (4 : ℚ) ^ s.r / s.blankWeight := by positivity
  have h2 : (0 : ℚ) ≤ (s.h : ℚ) * (Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℚ) := by
    positivity
  exact mul_pos h1 (by linarith)

/-- The cap is positive outside the degenerate branches of `output`. -/
theorem cap_pos (s : Estimator.Setup) (hη0 : 0 < s.η)
    (hnd : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0)) : 0 < s.cap := by
  have hne : s.h * s.g.Q ≠ 0 := fun h => hnd (Or.inr h)
  have hh : 1 ≤ s.h := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
  have hQ : 1 ≤ s.g.Q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  have hL : 1 ≤ s.L := Nat.mul_le_mul hh (ex_one_le_k s hQ hη0)
  have hJ := ex_one_le_J s hh hη0
  have hS := ex_one_le_steps s hh hQ hη0
  unfold Estimator.Setup.cap
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hL) hJ) hS) (by omega)

end Forest.Est
