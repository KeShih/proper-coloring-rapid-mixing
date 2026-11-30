import ColoringTriangleFree.OrderedLowerBounds
import ColoringTriangleFree.OrderedAverage

/-!
# Section 6 (general graphs): Proposition "Ordered contraction"

* `contraction_core`: for a vertex `v` of degree `Δ` and type `z`, nonempty `X ⊆ N_F(v)` with
  `x = |X|/Δ ∈ I_l`: `Δ⁻¹ ∑_{i ∈ X} ∫₀¹ J_{l,z,j_i}(1 - t̄_i - u t_i) du ≤ e₀ (b*_v - δ) h_z(x)`
  (the average of Proposition N over `i ∈ X`, combined with Lemma "Seven constraints and ten
  lower bounds").
* `ordered_contraction`: **Proposition O**, `OrderedContraction W F Δ b typ` for `Δ ≥ 6000` and
  every padded graph.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

lemma exists_slab {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ l : Fin 720, (l : ℝ) / 720 ≤ x ∧ x ≤ ((l : ℝ) + 1) / 720 := by
  have hnn : (0 : ℝ) ≤ 720 * x := by positivity
  by_cases h : ⌊720 * x⌋₊ < 720
  · refine ⟨⟨⌊720 * x⌋₊, h⟩, ?_, ?_⟩
    · have := Nat.floor_le hnn
      rw [div_le_iff₀ (by norm_num)]
      simp only
      linarith
    · have := Nat.lt_floor_add_one (720 * x)
      rw [le_div_iff₀ (by norm_num)]
      simp only
      linarith
  · have h' : 720 ≤ ⌊720 * x⌋₊ := not_lt.mp h
    have h2 : (720 : ℝ) ≤ 720 * x :=
      le_trans (by exact_mod_cast h') (Nat.floor_le hnn)
    refine ⟨⟨719, by norm_num⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num)]
      simp only
      push_cast
      linarith
    · rw [le_div_iff₀ (by norm_num)]
      simp only
      push_cast
      linarith

section Contraction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Witness} {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
  {b : V → ℝ} {typ : V → Fin 112}

lemma resDeg_le_one (hS : Setting W F Δ b typ) (S : Finset V) (i : V) :
    resDeg F Δ S i ≤ 1 := by
  have hΔ := hS.Δpos
  unfold resDeg
  rw [div_le_one hΔ]
  have h1 : (F.neighborFinset i ∩ S).card ≤ F.degree i := by
    rw [← F.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  exact_mod_cast h1.trans (hS.hdeg i)

lemma resDeg_le_x (hS : Setting W F Δ b typ) (X : Finset V) {x : ℝ}
    (hx : x * (Δ : ℝ) = (X.card : ℝ)) (i : V) : resDeg F Δ X i ≤ x := by
  have hΔ := hS.Δpos
  unfold resDeg
  rw [div_le_iff₀ hΔ, hx]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- The residual degree of the child at `w_p`: the neighbours of `w_p` deleted before it becomes
a child are `v`, its neighbours among `w_1, …, w_{p-1}`, and its neighbours in `N(v) \ S` are
not in `S` at all. -/
lemma child_resDeg_le (hS : Setting W F Δ b typ) {S : Finset V} {v : V} {ws : List V}
    (hws : ws.toFinset = F.neighborFinset v ∩ S) (p : Fin ws.length) :
    resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p) ≤
      1 - resDeg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) (ws.get p) -
        (1 + ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card : ℝ)) / (Δ : ℝ) := by
  have hΔ := hS.Δpos
  set i := ws.get p with hi
  set P := (ws.take p.1).toFinset with hP
  have himem : i ∈ F.neighborFinset v ∩ S := by
    rw [← hws, List.mem_toFinset]; exact List.get_mem ws p
  have hPsub : ∀ u ∈ P, u ∈ F.neighborFinset v ∩ S := by
    intro u hu
    rw [← hws, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hu)
  have hvi : v ∈ F.neighborFinset i := by
    rw [SimpleGraph.mem_neighborFinset]
    have := (Finset.mem_inter.mp himem).1
    rw [SimpleGraph.mem_neighborFinset] at this
    exact this.symm
  have hd1 : Disjoint (F.neighborFinset i ∩ (S \ insert v P))
      (F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S))) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hu1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
    have hu2 := Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2
    exact hu2.2 (Finset.mem_inter.mpr ⟨hu2.1, hu1⟩)
  have hd2 : Disjoint ((F.neighborFinset i ∩ (S \ insert v P)) ∪
      (F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S))))
      (F.neighborFinset i ∩ P) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have huP := (Finset.mem_inter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
      exact this (Finset.mem_insert_of_mem huP)
    · have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
      exact this (hPsub u huP)
  have hd3 : Disjoint (((F.neighborFinset i ∩ (S \ insert v P)) ∪
      (F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S)))) ∪
      (F.neighborFinset i ∩ P)) {v} := by
    rw [Finset.disjoint_singleton_right]
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
        exact this (Finset.mem_insert_self v P)
      · have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
        exact F.notMem_neighborFinset_self v this
    · have := (Finset.mem_inter.mp (hPsub v (Finset.mem_inter.mp h).2)).1
      exact F.notMem_neighborFinset_self v this
  have hsub : (((F.neighborFinset i ∩ (S \ insert v P)) ∪
      (F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S)))) ∪
      (F.neighborFinset i ∩ P)) ∪ {v} ⊆ F.neighborFinset i := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) ?_
    exact Finset.singleton_subset_iff.mpr hvi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_singleton,
    F.card_neighborFinset_eq_degree] at hcard
  have hcard2 := hcard.trans (hS.hdeg i)
  have hcard3 : ((F.neighborFinset i ∩ (S \ insert v P)).card : ℝ) +
      ((F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S))).card : ℝ) +
      ((F.neighborFinset i ∩ P).card : ℝ) + 1 ≤ (Δ : ℝ) := by
    exact_mod_cast hcard2
  unfold resDeg
  rw [div_le_iff₀ hΔ]
  have e : (1 - ((F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S))).card : ℝ) /
      (Δ : ℝ) - (1 + ((F.neighborFinset i ∩ P).card : ℝ)) / (Δ : ℝ)) * (Δ : ℝ) = (Δ : ℝ) -
      ((F.neighborFinset i ∩ (F.neighborFinset v \ (F.neighborFinset v ∩ S))).card : ℝ) -
      (1 + ((F.neighborFinset i ∩ P).card : ℝ)) := by
    field_simp
  rw [e]
  linarith

/-- The summand of the contraction inequality for the child at `w_p` is at most
`J_{l,z,j}(ξ)`, `ξ` the residual degree of the child. -/
lemma summand_le_J (hS : Setting W F Δ b typ) (S : Finset V) (v : V) (ws : List V)
    (p : Fin ws.length) (l : Fin 720) (hl0 : (l : ℝ) / 720 ≤ resDeg F Δ S v)
    (hl1 : resDeg F Δ S v ≤ ((l : ℝ) + 1) / 720) :
    W.h (typ (ws.get p)) (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
      occE (slopeK (resDeg F Δ S v))
        (slopeK (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)))
        (ENNReal.ofReal
          (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p) / (sG - deltaG)))
        (rhoG *
          Real.sqrt (W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)) /
          Real.sqrt
            (W.h (typ (ws.get p))
                (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
              (bStar W F Δ b typ (ws.get p) - deltaG))) ≤
      W.Jfun l (typ v) (typ (ws.get p))
        (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) := by
  refine le_Jfun W l (typ v) (typ (ws.get p)) (resDeg_nonneg F Δ _ _) (resDeg_le_one hS _ _)
    hl0 hl1 ?_ ?_ ?_ ?_
  · linarith [hS.B_succ_le_bStar v]
  · linarith [hS.bStar_le_B v]
  · linarith [hS.B_succ_le_bStar (ws.get p)]
  · linarith [hS.bStar_le_B (ws.get p)]

/-- The average of Proposition N over `i ∈ X`, combined with Lemma "Seven constraints and ten
lower bounds". -/
theorem contraction_core (hS : Setting W F Δ b typ) (hN : PropN W) {v : V}
    (hv : F.degree v = Δ) {X : Finset V} (hX : X ⊆ F.neighborFinset v) (hXne : X.Nonempty)
    {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ)) (l : Fin 720)
    (hl0 : (l : ℝ) / 720 ≤ x) (hl1 : x ≤ ((l : ℝ) + 1) / 720) :
    (1 / (Δ : ℝ)) * ∑ i ∈ X, ∫ u in (0 : ℝ)..1, W.Jfun l (typ v) (typ i)
        (1 - resDeg F Δ (F.neighborFinset v \ X) i - u * resDeg F Δ X i) ≤
      e0G * (bStar W F Δ b typ v - deltaG) * W.h (typ v) x := by
  have hΔ := hS.Δpos
  have hcardpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hxpos : 0 < x := by
    by_contra hneg
    push Not at hneg
    have : x * (Δ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hΔ.le
    linarith
  have hlle : ((l : ℝ) + 1) / 720 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have : (l : ℕ) + 1 ≤ 720 := l.2
    exact_mod_cast this
  have hx1 : x ≤ 1 := hl1.trans hlle
  have hϑ0 : 0 ≤ 720 * x - (l : ℝ) := by
    rw [div_le_iff₀ (by norm_num)] at hl0; linarith
  have hϑ1 : 0 ≤ 1 - (720 * x - (l : ℝ)) := by
    rw [le_div_iff₀ (by norm_num)] at hl1; linarith
  -- Proposition N at every `i ∈ X`
  have hNi : ∀ i ∈ X, x * (∫ u in (0 : ℝ)..1, W.Jfun l (typ v) (typ i)
        (1 - resDeg F Δ (F.neighborFinset v \ X) i - u * resDeg F Δ X i)) + 2 / 10000000 ≤
      (1 - (720 * x - (l : ℝ))) * W.Lrow l (typ v) (typ i) l.castSucc x (resDeg F Δ X i)
          (resDeg F Δ (F.neighborFinset v \ X) i) +
        (720 * x - (l : ℝ)) * W.Lrow l (typ v) (typ i) l.succ x (resDeg F Δ X i)
          (resDeg F Δ (F.neighborFinset v \ X) i) := by
    intro i _
    exact hN l (typ v) (typ i) x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i)
      hl0 hl1 (resDeg_nonneg F Δ X i) (resDeg_le_x hS X hx i)
      (resDeg_nonneg F Δ _ i) (resDeg_sdiff_le hv hS.hΔ hX hx i)
  have hsum := Finset.sum_le_sum hNi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hL0 := sum_Lrow_le hS hv hX hx l hl1 l.castSucc
  have hL1 := sum_Lrow_le hS hv hX hx l hl1 l.succ
  have hc0 : ((l.castSucc : Fin 721) : ℝ) = (l : ℝ) := by simp
  have hc1 : ((l.succ : Fin 721) : ℝ) = (l : ℝ) + 1 := by simp
  rw [hc0] at hL0
  rw [hc1] at hL1
  have haff := W.h_affine (typ v) l x hl0 hl1
  have h1 := mul_le_mul_of_nonneg_left hL0 hϑ1
  have h2 := mul_le_mul_of_nonneg_left hL1 hϑ0
  -- combine
  have hmain : x * ∑ i ∈ X, ∫ u in (0 : ℝ)..1, W.Jfun l (typ v) (typ i)
        (1 - resDeg F Δ (F.neighborFinset v \ X) i - u * resDeg F Δ X i) ≤
      (X.card : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000) := by
    have e : (1 - (720 * x - (l : ℝ))) * ((X.card : ℝ) *
          (e0G * bStar W F Δ b typ v * W.h (typ v) ((l : ℝ) / 720))) +
        (720 * x - (l : ℝ)) * ((X.card : ℝ) *
          (e0G * bStar W F Δ b typ v * W.h (typ v) (((l : ℝ) + 1) / 720))) =
        (X.card : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x) := by
      rw [haff]; ring
    linarith
  -- divide by `|X| = x Δ`
  have hh1 : W.h (typ v) x ≤ 1 := W.h_upper (typ v) x ⟨hxpos.le, hx1⟩
  have hh0 : 0 ≤ W.h (typ v) x := by
    have := W.h_lower (typ v) x ⟨hxpos.le, hx1⟩
    linarith
  rw [← hx] at hmain
  have hmain2 : ∑ i ∈ X, ∫ u in (0 : ℝ)..1, W.Jfun l (typ v) (typ i)
        (1 - resDeg F Δ (F.neighborFinset v \ X) i - u * resDeg F Δ X i) ≤
      (Δ : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000) := by
    have e : x * (Δ : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000) =
        x * ((Δ : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000)) := by ring
    rw [e] at hmain
    exact le_of_mul_le_mul_left hmain hxpos
  have h3 := mul_le_mul_of_nonneg_left hmain2 (show (0 : ℝ) ≤ 1 / (Δ : ℝ) by positivity)
  have e2 : 1 / (Δ : ℝ) * ((Δ : ℝ) * (e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000)) =
      e0G * bStar W F Δ b typ v * W.h (typ v) x - 2 / 10000000 := by
    field_simp
  rw [e2] at h3
  have h4 : e0G * deltaG * W.h (typ v) x ≤ 2 / 10000000 := by
    have : e0G * deltaG * W.h (typ v) x ≤ e0G * deltaG * 1 :=
      mul_le_mul_of_nonneg_left hh1 (mul_nonneg e0G_pos.le deltaG_pos.le)
    have h5 : e0G * deltaG * 1 ≤ 2 / 10000000 := by unfold e0G deltaG; norm_num
    linarith
  have e3 : e0G * (bStar W F Δ b typ v - deltaG) * W.h (typ v) x =
      e0G * bStar W F Δ b typ v * W.h (typ v) x - e0G * deltaG * W.h (typ v) x := by ring
  rw [e3]
  linarith

/-- **Proposition O (ordered contraction)** with `Δ₃ = 6000`. -/
theorem ordered_contraction (hS : Setting W F Δ b typ) (hN : PropN W) (hΔ3 : 6000 ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ) : OrderedContraction W F Δ b typ := by
  intro S v hvS
  have hΔ := hS.Δpos
  have hx0 : 0 ≤ resDeg F Δ S v := resDeg_nonneg F Δ S v
  have hx1 : resDeg F Δ S v ≤ 1 := resDeg_le_one hS S v
  obtain ⟨l, hl0, hl1⟩ := exists_slab hx0 hx1
  have hβ := hS.bStar_sub_pos v
  have hh : 1 / 500 ≤ W.h (typ v) (resDeg F Δ S v) := W.h_lower _ _ ⟨hx0, hx1⟩
  rw [exp_mul_rhoG_sq]
  have hx : resDeg F Δ S v * (Δ : ℝ) = ((F.neighborFinset v ∩ S).card : ℝ) := by
    unfold resDeg; field_simp
  by_cases hdeg : F.degree v = Δ
  · -- original vertices
    by_cases hXne : (F.neighborFinset v ∩ S).Nonempty
    · obtain ⟨ws, hnd, hws, hsum⟩ := exists_ordering F (F.neighborFinset v ∩ S).card
        (F.neighborFinset v ∩ S) rfl
        (fun i n => W.Jfun l (typ v) (typ i)
          (1 - resDeg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) i -
            (1 + (n : ℝ)) / (Δ : ℝ)))
      refine ⟨ws, hnd, hws, ?_⟩
      have hterm : ∀ p : Fin ws.length,
          W.h (typ (ws.get p)) (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
            occE (slopeK (resDeg F Δ S v))
              (slopeK (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)))
              (ENNReal.ofReal
                (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p) / (sG - deltaG)))
              (rhoG *
                Real.sqrt (W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)) /
                Real.sqrt
                  (W.h (typ (ws.get p))
                      (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
                    (bStar W F Δ b typ (ws.get p) - deltaG))) ≤
          W.Jfun l (typ v) (typ (ws.get p))
            (1 - resDeg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) (ws.get p) -
              (1 + ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card : ℝ)) /
                (Δ : ℝ)) := by
        intro p
        refine (summand_le_J hS S v ws p l hl0 hl1).trans ?_
        refine Jfun_mono W l _ _ (child_resDeg_le hS hws p) ?_
        have h1 := resDeg_nonneg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) (ws.get p)
        have h2 : 0 ≤ (1 + ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card : ℝ)) /
            (Δ : ℝ) := by positivity
        linarith
      have h1 := (Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hterm p)).trans hsum
      have h2 : ∀ i ∈ F.neighborFinset v ∩ S,
          avgF (fun n => W.Jfun l (typ v) (typ i)
            (1 - resDeg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) i -
              (1 + (n : ℝ)) / (Δ : ℝ))) ((F.neighborFinset i ∩ (F.neighborFinset v ∩ S)).card) ≤
          ∫ u in (0 : ℝ)..1, W.Jfun l (typ v) (typ i)
            (1 - resDeg F Δ (F.neighborFinset v \ (F.neighborFinset v ∩ S)) i -
              u * resDeg F Δ (F.neighborFinset v ∩ S) i) := by
        intro i _
        exact avg_le_integral (W.Jfun l (typ v) (typ i))
          (fun a b hab hb => Jfun_mono W l (typ v) (typ i) hab hb)
          (resDeg_nonneg F Δ _ i) hΔ _
      have h3 := h1.trans (Finset.sum_le_sum h2)
      have h4 := contraction_core hS hN hdeg Finset.inter_subset_left hXne hx l hl0 hl1
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
    · refine ⟨[], List.nodup_nil, ?_, ?_⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hXne]; rfl
      · simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        have := e0G_pos
        positivity
  · -- leaves
    have hdeg1 : F.degree v ≤ 1 := by
      by_contra hcon
      exact hdeg (hpad v (by omega))
    have hcard : (F.neighborFinset v ∩ S).card ≤ 1 := by
      refine le_trans ?_ hdeg1
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    refine ⟨(F.neighborFinset v ∩ S).toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
    set ws := (F.neighborFinset v ∩ S).toList with hws
    have hlen : ws.length ≤ 1 := by rw [hws, Finset.length_toList]; exact hcard
    have hterm : ∀ p : Fin ws.length,
        W.h (typ (ws.get p)) (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
          occE (slopeK (resDeg F Δ S v))
            (slopeK (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)))
            (ENNReal.ofReal
              (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p) / (sG - deltaG)))
            (rhoG *
              Real.sqrt (W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)) /
              Real.sqrt
                (W.h (typ (ws.get p))
                    (resDeg F Δ (S \ insert v (ws.take p.1).toFinset) (ws.get p)) *
                  (bStar W F Δ b typ (ws.get p) - deltaG))) ≤ 5 := by
      intro p
      exact (summand_le_J hS S v ws p l hl0 hl1).trans
        (Jfun_le_five W l _ _ (resDeg_le_one hS _ _))
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hterm p)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hlen' : (ws.length : ℝ) ≤ 1 := by exact_mod_cast hlen
    have h5 : (1 / (Δ : ℝ)) * ((ws.length : ℝ) * 5) ≤ 5 / 6000 := by
      have hΔ6 : (6000 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ3
      have h6 : (1 / (Δ : ℝ)) ≤ 1 / 6000 := one_div_le_one_div_of_le (by norm_num) hΔ6
      have h7 : (ws.length : ℝ) * 5 ≤ 5 := by linarith
      have h8 : (0 : ℝ) ≤ (ws.length : ℝ) * 5 := by positivity
      calc (1 / (Δ : ℝ)) * ((ws.length : ℝ) * 5) ≤ (1 / 6000) * 5 :=
            mul_le_mul h6 h7 h8 (by norm_num)
        _ = 5 / 6000 := by norm_num
    have h9 : (5 : ℝ) / 6000 ≤
        e0G * (bStar W F Δ b typ v - deltaG) * W.h (typ v) (resDeg F Δ S v) := by
      have hb : sG - deltaG ≤ bStar W F Δ b typ v - deltaG := by linarith [hS.sG_le_bStar v]
      have h10 : e0G * (sG - deltaG) * (1 / 500) ≤
          e0G * (bStar W F Δ b typ v - deltaG) * W.h (typ v) (resDeg F Δ S v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb e0G_pos.le) hh (by norm_num)
          (mul_nonneg e0G_pos.le hβ.le)
      have h11 : (5 : ℝ) / 6000 ≤ e0G * (sG - deltaG) * (1 / 500) := by
        unfold e0G sG deltaG; norm_num
      linarith
    exact ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans h5).trans h9

end Contraction

end ColoringTriangleFree.OC
