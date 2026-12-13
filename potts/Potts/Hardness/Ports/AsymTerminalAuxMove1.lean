import Potts.Hardness.Ports.AsymTerminalAuxConc2
import Potts.Hardness.Ports.AsymTerminalAuxSwitch

/-!
# Layer (ii), §3 helpers: single moves in mass form

Masses over joint colourings `X, Y` of the two replicas:
* `MJ` — the `(s, t)`-labelled deficient mass with joint terminal arrays `(aL, aR)`;
* `MJc` — the same mass restricted to joint edge tables at distance `< δ` from a table `P`.

`leftMove`, `rightMove`: the switch inequalities with the witness counts bounded by the
edge table (`card_outL_ge`, `card_outL_le`, …), divided by `nΔ`:
`T_ij ((P_{i'j} - δ) - m/n) MJc_δ(a) ≤ T_{i'j} (P_ij + δ + 2/(nΔ)) MJc_{δ+2/(nΔ)}(a')`.
`MJ_le_MJc_add`, `MJc_le_MJ`: comparison of labelled and localized masses (labels of tables
near `Q_s ⊗ Q_t`, and of labelled tables far from it). `Zd_eq`, `BadD_eq`: the normaliser
and the bad mass over joint colourings.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d m : ℕ} {B : ℝ}

theorem sum_reorder4 {α β γ κ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset κ) (f : α → β → γ → κ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ w ∈ v, f a b c w =
      ∑ c ∈ u, ∑ w ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c w := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ w ∈ v, f a b c w
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ w ∈ v, f a b c w := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ w ∈ v, ∑ b ∈ t, f a b c w :=
        sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ w ∈ v, ∑ b ∈ t, f a b c w := sum_comm
    _ = ∑ c ∈ u, ∑ w ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c w := sum_congr rfl fun c _ => sum_comm

theorem defZ_sq {n : ℕ} (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) :
    defZ q B σ e ^ 2 = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      W2 q B σ e X Y := by
  have h1 : defZ q B σ e ^ 2 = ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
      ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
        defWeight B σ e x₁ y₁ * defWeight B σ e x₂ y₂ := by
    rw [sq]; unfold defZ
    rw [sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    rw [mul_sum]
  rw [h1, ← sum_four_eq (fun X Y => W2 q B σ e X Y)]
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
    sum_congr rfl fun y₂ _ => ?_
  rw [defWeight_mul]; rfl

/-- The deficient normaliser over joint colourings. -/
theorem Zd_eq (n : ℕ) : Zd q d m B n =
    ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
      ∑ e : Fin m → Fin n × Fin (d + 1), if DistinctEnds σ e then W2 q B σ e X Y else 0 := by
  calc Zd q d m B n = ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          (if DistinctEnds σ e then W2 q B σ e X Y else 0) := by
        unfold Zd
        refine sum_congr rfl fun σ _ => sum_congr rfl fun e _ => ?_
        by_cases hD : DistinctEnds σ e
        · simp only [hD, if_true]; exact defZ_sq σ e
        · simp only [hD, if_false, sum_const_zero]
    _ = _ := sum_reorder4 _ _ _ _ _

/-- The bad mass over joint colourings. -/
theorem BadD_eq (δ : ℝ) (n : ℕ) : BadD q d m B δ n =
    ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
      ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e ∧ δ ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B) then
          W2 q B σ e X Y else 0 := by
  calc BadD q d m B δ n = ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          (if DistinctEnds σ e ∧ δ ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B) then
            W2 q B σ e X Y else 0) := by
        unfold BadD
        refine sum_congr rfl fun σ _ => sum_congr rfl fun e _ => ?_
        have hb : badW q d B δ σ e = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
            (if δ ≤ Metric.infDist (edgeTable σ X Y) (prodTables q d B) then
              W2 q B σ e X Y else 0) := by
          rw [← sum_four_eq (fun X Y => if δ ≤ Metric.infDist (edgeTable σ X Y)
            (prodTables q d B) then W2 q B σ e X Y else 0)]
          unfold badW
          refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
            sum_congr rfl fun y₂ _ => ?_
          rw [defWeight_mul]; rfl
        rw [hb]
        by_cases hD : DistinctEnds σ e
        · simp only [hD, if_true, true_and]
        · simp only [hD, if_false, false_and, sum_const_zero]
    _ = _ := sum_reorder4 _ _ _ _ _

/-- The joint label `(s, t)` of a joint table. -/
def Lab (F : FinitePhases q) (B : ℝ) (s t : Fin F.N) (J : Fin q × Fin q → Fin q × Fin q → ℝ) :
    Prop :=
  F.IsPhaseOf B (proj1 J) s ∧ F.IsPhaseOf B (proj2 J) t

/-- The `(s, t)`-labelled deficient mass with joint terminal arrays `(aL, aR)`. -/
def MJ (F : FinitePhases q) (B : ℝ) (s t : Fin F.N) (d n : ℕ) (aL aR : Fin m → Fin q × Fin q) :
    ℝ :=
  ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
    ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ Lab F B s t (edgeTable σ X Y)
      then W2 q B σ e X Y else 0

/-- The deficient mass with joint arrays `(aL, aR)` and joint table `δ`-close to `P`. -/
def MJc (q : ℕ) (B : ℝ) (d n : ℕ) (P : Fin q × Fin q → Fin q × Fin q → ℝ) (δ : ℝ)
    (aL aR : Fin m → Fin q × Fin q) : ℝ :=
  ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, ∑ σ : Cfg n (d + 1),
    ∑ e : Fin m → Fin n × Fin (d + 1),
      if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
      then W2 q B σ e X Y else 0

theorem MJ_nonneg (hB : 0 ≤ B) (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (aL aR : Fin m → Fin q × Fin q) : 0 ≤ MJ F B s t d n aL aR := by
  unfold MJ
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => ?_
  split_ifs
  · exact W2_nonneg hB _ _ _ _
  · exact le_rfl

theorem MJc_nonneg (hB : 0 ≤ B) (n : ℕ) (P : Fin q × Fin q → Fin q × Fin q → ℝ) (δ : ℝ)
    (aL aR : Fin m → Fin q × Fin q) : 0 ≤ MJc q B d n P δ aL aR := by
  unfold MJc
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => ?_
  split_ifs
  · exact W2_nonneg hB _ _ _ _
  · exact le_rfl

theorem MJ_le_Zd (hB : 0 ≤ B) (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (aL aR : Fin m → Fin q × Fin q) : MJ F B s t d n aL aR ≤ Zd q d m B n := by
  rw [Zd_eq]
  unfold MJ
  refine sum_le_sum fun X _ => sum_le_sum fun Y _ => sum_le_sum fun σ _ =>
    sum_le_sum fun e _ => ?_
  by_cases hc : DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧
      Lab F B s t (edgeTable σ X Y)
  · rw [if_pos hc, if_pos hc.1]
  · rw [if_neg hc]
    split_ifs
    · exact W2_nonneg hB _ _ _ _
    · exact le_rfl

/-- Labelled mass is localized mass plus bad mass. -/
theorem MJ_le_MJc_add (hB : 0 ≤ B) (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (P : Fin q × Fin q → Fin q × Fin q → ℝ) {δ : ℝ}
    (hlab : ∀ J, Lab F B s t J → δ ≤ dist J P → δ ≤ Metric.infDist J (prodTables q d B))
    (aL aR : Fin m → Fin q × Fin q) :
    MJ F B s t d n aL aR ≤ MJc q B d n P δ aL aR + BadD q d m B δ n := by
  rw [BadD_eq]
  unfold MJ MJc
  simp only [← sum_add_distrib]
  refine sum_le_sum fun X _ => sum_le_sum fun Y _ => sum_le_sum fun σ _ =>
    sum_le_sum fun e _ => ?_
  have hW := W2_nonneg hB σ e X Y
  by_cases hc : DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧
      Lab F B s t (edgeTable σ X Y)
  · rw [if_pos hc]
    obtain ⟨hD, hL, hR, hLab⟩ := hc
    by_cases hd : dist (edgeTable σ X Y) P < δ
    · rw [if_pos ⟨hD, hL, hR, hd⟩]
      split_ifs <;> linarith
    · rw [if_neg (fun h => hd h.2.2.2), if_pos ⟨hD, hlab _ hLab (not_lt.1 hd)⟩, zero_add]
  · rw [if_neg hc]
    split_ifs <;> linarith

/-- Localized mass near `P = Q_s ⊗ Q_t` is labelled `(s, t)`. -/
theorem MJc_le_MJ (hB : 0 ≤ B) (F : FinitePhases q) (s t : Fin F.N) (n : ℕ)
    (P : Fin q × Fin q → Fin q × Fin q → ℝ) {δ : ℝ}
    (hlab : ∀ J, dist J P < δ → Lab F B s t J) (aL aR : Fin m → Fin q × Fin q) :
    MJc q B d n P δ aL aR ≤ MJ F B s t d n aL aR := by
  unfold MJ MJc
  refine sum_le_sum fun X _ => sum_le_sum fun Y _ => sum_le_sum fun σ _ =>
    sum_le_sum fun e _ => ?_
  by_cases hc : DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧
      dist (edgeTable σ X Y) P < δ
  · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hlab _ hc.2.2.2⟩]
  · rw [if_neg hc]
    split_ifs
    · exact W2_nonneg hB _ _ _ _
    · exact le_rfl

theorem typ_eq_mul {n : ℕ} (hn : 0 < n) (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1))
    (i j : Fin q × Fin q) :
    (typ X Y σ i j : ℝ) = ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * edgeTable σ X Y i j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [edgeTable_eq_typeTable]; simp only [typeTable]; field_simp

/-- **Left move** in mass form. -/
theorem leftMove (hB : 0 ≤ B) (u : Fin m) {i i' j : Fin q × Fin q}
    {aL aR : Fin m → Fin q × Fin q} (hi : aL u = i) (P : Fin q × Fin q → Fin q × Fin q → ℝ)
    (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    TT q B i j * ((P i' j - δ) - m / n) * MJc q B d n P δ aL aR ≤
      TT q B i' j * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        MJc q B d n P (δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) (Function.update aL u i') aR := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by positivity
  have hmn : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((m : ℝ) / n) = m * ((d : ℝ) + 1) := by
    push_cast; field_simp
  have hper : ∀ X Y : Fin n → Fin q × Fin q,
      TT q B i j * ((P i' j - δ) - m / n) * (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
        then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
      TT q B i' j * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧ termR σ e Y = aR ∧
          dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
        then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    intro X Y
    have hsw := switchL_le hB u hi X Y (fun σ => dist (edgeTable σ X Y) P < δ)
      (fun σ => dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))
      (fun σ a b hσ => by
        have h1 := dist_edgeTable_swap σ a b X Y
        have h2 := dist_triangle (edgeTable (σ * Equiv.swap a b) X Y) (edgeTable σ X Y) P
        try dsimp only at hσ ⊢
        linarith) (i' := i') (j := j) (aR := aR)
    have hlow : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i' j - δ) - m / n) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y else 0) ≤
        ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y * #(outL σ e X Y i' j) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      split_ifs with hc
      · have hW := W2_nonneg hB σ e X Y
        have h1 := card_outL_ge σ e X Y i' j
        have h2 := (abs_le.1 (abs_entry_le_dist (edgeTable σ X Y) P i' j)).1
        have h3 := typ_eq_mul (d := d) hn X Y σ i' j
        have hE : P i' j - δ ≤ edgeTable σ X Y i' j := by linarith [hc.2.2.2]
        have hLE := mul_le_mul_of_nonneg_left hE hL0.le
        have h4 : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i' j - δ) - m / n) ≤
            #(outL σ e X Y i' j) := by
          rw [mul_sub, hmn]; linarith
        calc ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i' j - δ) - m / n) * W2 q B σ e X Y
            = W2 q B σ e X Y * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i' j - δ) - m / n)) := by
              ring
          _ ≤ W2 q B σ e X Y * #(outL σ e X Y i' j) := mul_le_mul_of_nonneg_left h4 hW
      · rw [mul_zero]
    have hup : (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧ termR σ e Y = aR ∧
            dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
          then W2 q B σ e X Y * #(outL σ e X Y i j) else 0) ≤
        ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧ termR σ e Y = aR ∧
            dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
          then W2 q B σ e X Y else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      split_ifs with hc
      · have hW := W2_nonneg hB σ e X Y
        have h1 : (#(outL σ e X Y i j) : ℝ) ≤ typ X Y σ i j := by
          exact_mod_cast card_outL_le σ e X Y i j
        have h2 := (abs_le.1 (abs_entry_le_dist (edgeTable σ X Y) P i j)).2
        have h3 := typ_eq_mul (d := d) hn X Y σ i j
        have hE : edgeTable σ X Y i j ≤ P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          linarith [hc.2.2.2]
        have hLE := mul_le_mul_of_nonneg_left hE hL0.le
        have h4 : (#(outL σ e X Y i j) : ℝ) ≤ ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
            (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) := by linarith
        calc W2 q B σ e X Y * #(outL σ e X Y i j)
            ≤ W2 q B σ e X Y * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
                (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left h4 hW
          _ = _ := by ring
      · rw [mul_zero]
    have hT := TT_nonneg (q := q) hB i j
    have hT' := TT_nonneg (q := q) hB i' j
    calc TT q B i j * ((P i' j - δ) - m / n) * (∑ σ : Cfg n (d + 1),
          ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
        = TT q B i j * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i' j - δ) - m / n) *
          (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧
              dist (edgeTable σ X Y) P < δ then W2 q B σ e X Y else 0)) := by ring
      _ ≤ TT q B i j * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y * #(outL σ e X Y i' j) else 0 := mul_le_mul_of_nonneg_left hlow hT
      _ ≤ _ := hsw
      _ ≤ TT q B i' j * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
          (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
          (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧ termR σ e Y = aR ∧
              dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
            then W2 q B σ e X Y else 0)) := mul_le_mul_of_nonneg_left hup hT'
      _ = _ := by ring
  have htot : TT q B i j * ((P i' j - δ) - m / n) * MJc q B d n P δ aL aR *
      ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
      TT q B i' j * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        MJc q B d n P (δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) (Function.update aL u i') aR *
        ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    unfold MJc
    rw [mul_sum, sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun X _ => ?_
    rw [mul_sum, sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun Y _ => ?_
    exact hper X Y
  exact le_of_mul_le_mul_right htot hL0

/-- **Right move** in mass form. -/
theorem rightMove (hB : 0 ≤ B) (u : Fin m) {i j j' : Fin q × Fin q}
    {aL aR : Fin m → Fin q × Fin q} (hj : aR u = j) (P : Fin q × Fin q → Fin q × Fin q → ℝ)
    (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    TT q B i j * ((P i j' - δ) - m / n) * MJc q B d n P δ aL aR ≤
      TT q B i j' * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        MJc q B d n P (δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) aL (Function.update aR u j') := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by positivity
  have hmn : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((m : ℝ) / n) = m * ((d : ℝ) + 1) := by
    push_cast; field_simp
  have hper : ∀ X Y : Fin n → Fin q × Fin q,
      TT q B i j * ((P i j' - δ) - m / n) * (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
        then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
      TT q B i j' * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = Function.update aR u j' ∧
          dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
        then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    intro X Y
    have hsw := switchR_le hB u hj X Y (fun σ => dist (edgeTable σ X Y) P < δ)
      (fun σ => dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))
      (fun σ a b hσ => by
        have h1 := dist_edgeTable_swap σ a b X Y
        have h2 := dist_triangle (edgeTable (σ * Equiv.swap a b) X Y) (edgeTable σ X Y) P
        try dsimp only at hσ ⊢
        linarith) (i := i) (j' := j') (aL := aL)
    have hlow : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i j' - δ) - m / n) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y else 0) ≤
        ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y * #(outR σ e X Y i j') else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      split_ifs with hc
      · have hW := W2_nonneg hB σ e X Y
        have h1 := card_outR_ge σ e X Y i j'
        have h2 := (abs_le.1 (abs_entry_le_dist (edgeTable σ X Y) P i j')).1
        have h3 := typ_eq_mul (d := d) hn X Y σ i j'
        have hE : P i j' - δ ≤ edgeTable σ X Y i j' := by linarith [hc.2.2.2]
        have hLE := mul_le_mul_of_nonneg_left hE hL0.le
        have h4 : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i j' - δ) - m / n) ≤
            #(outR σ e X Y i j') := by
          rw [mul_sub, hmn]; linarith
        calc ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i j' - δ) - m / n) * W2 q B σ e X Y
            = W2 q B σ e X Y * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i j' - δ) - m / n)) := by
              ring
          _ ≤ W2 q B σ e X Y * #(outR σ e X Y i j') := mul_le_mul_of_nonneg_left h4 hW
      · rw [mul_zero]
    have hup : (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = Function.update aR u j' ∧
            dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
          then W2 q B σ e X Y * #(outR σ e X Y i j) else 0) ≤
        ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = Function.update aR u j' ∧
            dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
          then W2 q B σ e X Y else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      split_ifs with hc
      · have hW := W2_nonneg hB σ e X Y
        have h1 : (#(outR σ e X Y i j) : ℝ) ≤ typ X Y σ i j := by
          exact_mod_cast card_outR_le σ e X Y i j
        have h2 := (abs_le.1 (abs_entry_le_dist (edgeTable σ X Y) P i j)).2
        have h3 := typ_eq_mul (d := d) hn X Y σ i j
        have hE : edgeTable σ X Y i j ≤ P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          linarith [hc.2.2.2]
        have hLE := mul_le_mul_of_nonneg_left hE hL0.le
        have h4 : (#(outR σ e X Y i j) : ℝ) ≤ ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
            (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) := by linarith
        calc W2 q B σ e X Y * #(outR σ e X Y i j)
            ≤ W2 q B σ e X Y * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
                (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left h4 hW
          _ = _ := by ring
      · rw [mul_zero]
    have hT := TT_nonneg (q := q) hB i j
    have hT' := TT_nonneg (q := q) hB i j'
    calc TT q B i j * ((P i j' - δ) - m / n) * (∑ σ : Cfg n (d + 1),
          ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y else 0) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
        = TT q B i j * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) * ((P i j' - δ) - m / n) *
          (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧
              dist (edgeTable σ X Y) P < δ then W2 q B σ e X Y else 0)) := by ring
      _ ≤ TT q B i j * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
          if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ dist (edgeTable σ X Y) P < δ
          then W2 q B σ e X Y * #(outR σ e X Y i j') else 0 := mul_le_mul_of_nonneg_left hlow hT
      _ ≤ _ := hsw
      _ ≤ TT q B i j' * (((n : ℝ) * ((d + 1 : ℕ) : ℝ)) *
          (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
          (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = Function.update aR u j' ∧
              dist (edgeTable σ X Y) P < δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))
            then W2 q B σ e X Y else 0)) := mul_le_mul_of_nonneg_left hup hT'
      _ = _ := by ring
  have htot : TT q B i j * ((P i j' - δ) - m / n) * MJc q B d n P δ aL aR *
      ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
      TT q B i j' * (P i j + δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) *
        MJc q B d n P (δ + 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) aL (Function.update aR u j') *
        ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    unfold MJc
    rw [mul_sum, sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun X _ => ?_
    rw [mul_sum, sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun Y _ => ?_
    exact hper X Y
  exact le_of_mul_le_mul_right htot hL0

end

end Potts.Hardness.Ports.AsymTerminal
