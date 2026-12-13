import Potts.Hardness.Ports.AsymTerminalAuxSetup

/-!
# Layer (ii), §3 helpers: the configuration switch between terminal arrays

Exact replacement of the data-level ratio (2) of 02 (PORTS §3) by a switch of the matching.
Fix joint colourings `X, Y : Fin n → [q]²` of the two replicas.

* **Left move** at slot `u` (joint colour `i` to `i'`, through a right colour `j`): for an
  ordinary stub `s'` whose left vertex is not a port, with `X s'.1 = i'` and `Y (σ s').1 = j`,
  `(σ, e, s') ↦ (σ ∘ (e u ↔ s'), e[u := s'], e u)`. The mark moves to `s'`; the old marked
  stub becomes ordinary and takes the old partner of `s'`.
* **Right move** at slot `u` (right colour `j` to `j'`, through a left colour `i`):
  `(σ, e, s') ↦ (σ ∘ (e u ↔ s'), e, s')` for `s'` whose right end is not a port.

Both maps are involutions; they preserve `D_m`, change exactly one terminal colour, change
the empirical edge table by at most `2/(nΔ)` in every entry, and satisfy the exact weight
identities `W' T(i', j) = W T(i, j)` (left) and `W' T(i, j') = W T(i, j)` (right)
(`swL_W2`, `swR_W2`). Summing over the involution gives `switchL_le`, `switchR_le`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {n d m q : ℕ} {B : ℝ}

/-- Two-replica deficient weight with joint colourings. -/
def W2 (q : ℕ) (B : ℝ) (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) : ℝ :=
  ∏ s ∈ univ.filter (fun s => s ∉ Set.range e), TT q B (X s.1) (Y (σ s).1)

/-- Left terminal colours. -/
def termL (e : Fin m → Fin n × Fin (d + 1)) (X : Fin n → Fin q × Fin q) : Fin m → Fin q × Fin q :=
  fun u => X (portL e u)

/-- Right terminal colours. -/
def termR (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) (Y : Fin n → Fin q × Fin q) :
    Fin m → Fin q × Fin q :=
  fun u => Y (portR σ e u)

/-- Witnesses of a left move: ordinary stubs at non-port left vertices of cell `(i', j)`. -/
def outL (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) (X Y : Fin n → Fin q × Fin q)
    (i' j : Fin q × Fin q) : Finset (Fin n × Fin (d + 1)) :=
  univ.filter fun s' => s'.1 ∉ Set.range (portL e) ∧ X s'.1 = i' ∧ Y (σ s').1 = j

/-- Witnesses of a right move: stubs whose right end is not a port, of cell `(i, j')`. -/
def outR (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) (X Y : Fin n → Fin q × Fin q)
    (i j' : Fin q × Fin q) : Finset (Fin n × Fin (d + 1)) :=
  univ.filter fun s' => (σ s').1 ∉ Set.range (portR σ e) ∧ X s'.1 = i ∧ Y (σ s').1 = j'

/-- The left switch. -/
def swL (u : Fin m) (z : Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1))) :
    Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1)) :=
  (z.1 * Equiv.swap (z.2.1 u) z.2.2, Function.update z.2.1 u z.2.2, z.2.1 u)

/-- The right switch. -/
def swR (u : Fin m) (z : Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1))) :
    Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1)) :=
  (z.1 * Equiv.swap (z.2.1 u) z.2.2, z.2.1, z.2.2)

theorem swL_involutive (u : Fin m) : Function.Involutive (swL (n := n) (d := d) u) := by
  rintro ⟨σ, e, s'⟩
  simp only [swL, Function.update_self, Function.update_idem, Function.update_eq_self]
  rw [Equiv.swap_comm s' (e u), mul_assoc, Equiv.swap_mul_self, mul_one]

theorem swR_involutive (u : Fin m) : Function.Involutive (swR (n := n) (d := d) u) := by
  rintro ⟨σ, e, s'⟩
  simp only [swR]
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem W2_nonneg (hB : 0 ≤ B) (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) : 0 ≤ W2 q B σ e X Y :=
  prod_nonneg fun _ _ => TT_nonneg hB _ _

theorem mul_swap_apply_left (σ : Cfg n (d + 1)) (a b : Fin n × Fin (d + 1)) :
    (σ * Equiv.swap a b) a = σ b := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem mul_swap_apply_right (σ : Cfg n (d + 1)) (a b : Fin n × Fin (d + 1)) :
    (σ * Equiv.swap a b) b = σ a := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

theorem mul_swap_apply_of_ne (σ : Cfg n (d + 1)) {a b x : Fin n × Fin (d + 1)} (ha : x ≠ a)
    (hb : x ≠ b) : (σ * Equiv.swap a b) x = σ x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

/-! ### Left move -/

section Left

variable (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) (u : Fin m)
  (s' : Fin n × Fin (d + 1))

theorem e_ne_of_notMem (hs' : s'.1 ∉ Set.range (portL e)) (v : Fin m) : e v ≠ s' :=
  fun h => hs' ⟨v, by rw [portL, h]⟩

theorem e_ne_e {σ : Cfg n (d + 1)} {e : Fin m → Fin n × Fin (d + 1)} (hD : DistinctEnds σ e)
    {v w : Fin m} (hvw : v ≠ w) : e v ≠ e w :=
  fun h => hvw (hD.1 (by simp only [portL, h]))

theorem swL_portR (hD : DistinctEnds σ e) (hs' : s'.1 ∉ Set.range (portL e)) :
    portR (σ * Equiv.swap (e u) s') (Function.update e u s') = portR σ e := by
  funext v
  by_cases hv : v = u
  · subst hv
    simp only [portR, Function.update_self]
    rw [mul_swap_apply_right]
  · simp only [portR, Function.update_of_ne hv]
    rw [mul_swap_apply_of_ne σ (e_ne_e hD hv) (e_ne_of_notMem e s' hs' v)]

theorem swL_D (hD : DistinctEnds σ e) (hs' : s'.1 ∉ Set.range (portL e)) :
    DistinctEnds (σ * Equiv.swap (e u) s') (Function.update e u s') := by
  refine ⟨?_, by rw [swL_portR σ e u s' hD hs']; exact hD.2⟩
  intro v w hvw
  simp only [portL] at hvw
  by_cases hv : v = u <;> by_cases hw : w = u
  · rw [hv, hw]
  · exfalso
    rw [hv, Function.update_self, Function.update_of_ne hw] at hvw
    exact hs' ⟨w, hvw.symm⟩
  · exfalso
    rw [hw, Function.update_self, Function.update_of_ne hv] at hvw
    exact hs' ⟨v, hvw⟩
  · rw [Function.update_of_ne hv, Function.update_of_ne hw] at hvw
    exact hD.1 hvw

theorem swL_termL (X : Fin n → Fin q × Fin q) {i' : Fin q × Fin q} (hX : X s'.1 = i') :
    termL (Function.update e u s') X = Function.update (termL e X) u i' := by
  funext v
  by_cases hv : v = u
  · subst hv; simp only [termL, portL, Function.update_self, hX]
  · simp only [termL, portL, Function.update_of_ne hv]

theorem swL_termR (hD : DistinctEnds σ e) (hs' : s'.1 ∉ Set.range (portL e))
    (Y : Fin n → Fin q × Fin q) :
    termR (σ * Equiv.swap (e u) s') (Function.update e u s') Y = termR σ e Y := by
  unfold termR; rw [swL_portR σ e u s' hD hs']

theorem swL_out (hD : DistinctEnds σ e) (hs' : s'.1 ∉ Set.range (portL e))
    (X Y : Fin n → Fin q × Fin q) {i j : Fin q × Fin q} (hi : X (e u).1 = i)
    (hj : Y (σ s').1 = j) :
    e u ∈ outL (σ * Equiv.swap (e u) s') (Function.update e u s') X Y i j := by
  simp only [outL, mem_filter, mem_univ, true_and]
  refine ⟨?_, hi, by rw [mul_swap_apply_left]; exact hj⟩
  rintro ⟨v, hv⟩
  simp only [portL] at hv
  by_cases hvu : v = u
  · rw [hvu, Function.update_self] at hv
    exact hs' ⟨u, by simp only [portL, hv]⟩
  · rw [Function.update_of_ne hvu] at hv
    exact hvu (hD.1 hv)

theorem swL_W2 (hD : DistinctEnds σ e) (hs' : s'.1 ∉ Set.range (portL e))
    (X Y : Fin n → Fin q × Fin q) {i i' j : Fin q × Fin q} (hi : X (e u).1 = i)
    (hX : X s'.1 = i') (hY : Y (σ s').1 = j) :
    W2 q B (σ * Equiv.swap (e u) s') (Function.update e u s') X Y * TT q B i' j =
      W2 q B σ e X Y * TT q B i j := by
  have hne : e u ≠ s' := e_ne_of_notMem e s' hs' u
  set S := univ.filter fun s : Fin n × Fin (d + 1) => s ∉ Set.range e with hS
  set S' := univ.filter fun s : Fin n × Fin (d + 1) =>
    s ∉ Set.range (Function.update e u s') with hS'
  have hs'S : s' ∈ S := by
    simp only [hS, mem_filter, mem_univ, true_and]
    rintro ⟨v, hv⟩; exact e_ne_of_notMem e s' hs' v hv
  have heuS' : e u ∈ S' := by
    simp only [hS', mem_filter, mem_univ, true_and]
    rintro ⟨v, hv⟩
    by_cases hvu : v = u
    · rw [hvu, Function.update_self] at hv; exact hne hv.symm
    · rw [Function.update_of_ne hvu] at hv; exact e_ne_e hD hvu hv
  have hEq : S.erase s' = S'.erase (e u) := by
    ext s
    simp only [hS, hS', mem_erase, mem_filter, mem_univ, true_and, Set.mem_range, not_exists]
    constructor
    · rintro ⟨hss', hsr⟩
      refine ⟨fun hse => hsr u hse.symm, fun v hv => ?_⟩
      by_cases hvu : v = u
      · rw [hvu, Function.update_self] at hv; exact hss' hv.symm
      · rw [Function.update_of_ne hvu] at hv; exact hsr v hv
    · rintro ⟨hseu, hsr⟩
      refine ⟨fun hss => ?_, fun v hv => ?_⟩
      · exact hsr u (by rw [Function.update_self, hss])
      · by_cases hvu : v = u
        · rw [hvu] at hv; exact hseu hv.symm
        · exact hsr v (by rw [Function.update_of_ne hvu]; exact hv)
  have hrest : ∏ s ∈ S'.erase (e u), TT q B (X s.1) (Y ((σ * Equiv.swap (e u) s') s).1) =
      ∏ s ∈ S.erase s', TT q B (X s.1) (Y (σ s).1) := by
    rw [← hEq]
    refine prod_congr rfl fun s hs => ?_
    have h1 : s ≠ s' := (mem_erase.1 hs).1
    have h2 : s ≠ e u := by
      have : s ∈ S'.erase (e u) := hEq ▸ hs
      exact (mem_erase.1 this).1
    rw [mul_swap_apply_of_ne σ h2 h1]
  unfold W2
  rw [← hS, ← hS', ← mul_prod_erase S _ hs'S, ← mul_prod_erase S' _ heuS', hrest,
    mul_swap_apply_left, hX, hY, hi]
  ring

end Left

/-! ### Right move -/

section Right

variable (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) (u : Fin m)
  (s' : Fin n × Fin (d + 1))

theorem notMem_range_of_portR (hs' : (σ s').1 ∉ Set.range (portR σ e)) : s' ∉ Set.range e := by
  rintro ⟨v, hv⟩; exact hs' ⟨v, by rw [portR, hv]⟩

theorem swR_portR (hD : DistinctEnds σ e) (hs' : (σ s').1 ∉ Set.range (portR σ e)) (v : Fin m) :
    portR (σ * Equiv.swap (e u) s') e v = if v = u then (σ s').1 else portR σ e v := by
  have hr := notMem_range_of_portR σ e s' hs'
  split_ifs with hv
  · subst hv; simp only [portR]; rw [mul_swap_apply_left]
  · simp only [portR]
    rw [mul_swap_apply_of_ne σ (e_ne_e hD hv) (fun h => hr ⟨v, h⟩)]

theorem swR_D (hD : DistinctEnds σ e) (hs' : (σ s').1 ∉ Set.range (portR σ e)) :
    DistinctEnds (σ * Equiv.swap (e u) s') e := by
  refine ⟨hD.1, ?_⟩
  intro v w hvw
  rw [swR_portR σ e u s' hD hs', swR_portR σ e u s' hD hs'] at hvw
  by_cases hv : v = u <;> by_cases hw : w = u
  · rw [hv, hw]
  · rw [if_pos hv, if_neg hw] at hvw; exact absurd ⟨w, hvw.symm⟩ hs'
  · rw [if_neg hv, if_pos hw] at hvw; exact absurd ⟨v, hvw⟩ hs'
  · rw [if_neg hv, if_neg hw] at hvw; exact hD.2 hvw

theorem swR_termR (hD : DistinctEnds σ e) (hs' : (σ s').1 ∉ Set.range (portR σ e))
    (Y : Fin n → Fin q × Fin q) {j' : Fin q × Fin q} (hY : Y (σ s').1 = j') :
    termR (σ * Equiv.swap (e u) s') e Y = Function.update (termR σ e Y) u j' := by
  funext v
  simp only [termR]
  rw [swR_portR σ e u s' hD hs']
  by_cases hv : v = u
  · subst hv; rw [if_pos rfl, Function.update_self, hY]
  · rw [if_neg hv, Function.update_of_ne hv]; rfl

theorem swR_out (hD : DistinctEnds σ e) (hs' : (σ s').1 ∉ Set.range (portR σ e))
    (X Y : Fin n → Fin q × Fin q) {i j : Fin q × Fin q} (hX : X s'.1 = i)
    (hj : Y (σ (e u)).1 = j) : s' ∈ outR (σ * Equiv.swap (e u) s') e X Y i j := by
  simp only [outR, mem_filter, mem_univ, true_and]
  refine ⟨?_, hX, by rw [mul_swap_apply_right]; exact hj⟩
  rintro ⟨v, hv⟩
  rw [mul_swap_apply_right, swR_portR σ e u s' hD hs'] at hv
  split_ifs at hv with hvu
  · exact hs' ⟨u, hv.symm⟩
  · exact hvu (hD.2 hv)

theorem swR_W2 (hD : DistinctEnds σ e) (hs' : (σ s').1 ∉ Set.range (portR σ e))
    (X Y : Fin n → Fin q × Fin q) {i j j' : Fin q × Fin q} (hX : X s'.1 = i)
    (hY : Y (σ s').1 = j') (hj : Y (σ (e u)).1 = j) :
    W2 q B (σ * Equiv.swap (e u) s') e X Y * TT q B i j' = W2 q B σ e X Y * TT q B i j := by
  have hr := notMem_range_of_portR σ e s' hs'
  set S := univ.filter fun s : Fin n × Fin (d + 1) => s ∉ Set.range e with hS
  have hs'S : s' ∈ S := by simp only [hS, mem_filter, mem_univ, true_and]; exact hr
  have hrest : ∏ s ∈ S.erase s', TT q B (X s.1) (Y ((σ * Equiv.swap (e u) s') s).1) =
      ∏ s ∈ S.erase s', TT q B (X s.1) (Y (σ s).1) := by
    refine prod_congr rfl fun s hs => ?_
    have h1 : s ≠ s' := (mem_erase.1 hs).1
    have h2 : s ≠ e u := by
      intro h
      have := (mem_filter.1 (mem_erase.1 hs).2).2
      exact this ⟨u, h.symm⟩
    rw [mul_swap_apply_of_ne σ h2 h1]
  unfold W2
  rw [← hS, ← mul_prod_erase S _ hs'S, ← mul_prod_erase S _ hs'S, hrest,
    mul_swap_apply_right, hX, hY, hj]
  ring

end Right

/-! ### Summing over the involutions -/

theorem sum_card_eq {α : Type*} [Fintype α] (C : Cfg n (d + 1) → α → Prop)
    [∀ σ e, Decidable (C σ e)] (W : Cfg n (d + 1) → α → ℝ) (O : Cfg n (d + 1) → α → Finset (Fin n × Fin (d + 1))) :
    ∑ σ : Cfg n (d + 1), ∑ e : α, (if C σ e then W σ e * #(O σ e) else 0) =
      ∑ z : Cfg n (d + 1) × α × (Fin n × Fin (d + 1)),
        (if C z.1 z.2.1 ∧ z.2.2 ∈ O z.1 z.2.1 then W z.1 z.2.1 else 0) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  by_cases hC : C σ e
  · rw [if_pos hC]
    simp only [hC, true_and]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  · rw [if_neg hC]
    simp only [hC, false_and, if_false, sum_const_zero]

/-- **Left switch inequality.** -/
theorem switchL_le (hB : 0 ≤ B) (u : Fin m) {i i' j : Fin q × Fin q}
    {aL aR : Fin m → Fin q × Fin q} (hi : aL u = i) (X Y : Fin n → Fin q × Fin q)
    (G G' : Cfg n (d + 1) → Prop) [DecidablePred G] [DecidablePred G']
    (hG : ∀ σ a b, G σ → G' (σ * Equiv.swap a b)) :
    TT q B i j * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        (if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ then
          W2 q B σ e X Y * #(outL σ e X Y i' j) else 0) ≤
      TT q B i' j * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        (if DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧ termR σ e Y = aR ∧
            G' σ then W2 q B σ e X Y * #(outL σ e X Y i j) else 0) := by
  rw [sum_card_eq (fun σ e => DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ)
      (fun σ e => W2 q B σ e X Y) (fun σ e => outL σ e X Y i' j),
    sum_card_eq (fun σ e => DistinctEnds σ e ∧ termL e X = Function.update aL u i' ∧
      termR σ e Y = aR ∧ G' σ) (fun σ e => W2 q B σ e X Y) (fun σ e => outL σ e X Y i j),
    mul_sum, mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (swL_involutive u))]
  refine sum_le_sum fun z _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  have key : ∀ w : Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1)),
      TT q B i j * (if (DistinctEnds w.1 w.2.1 ∧ termL w.2.1 X = aL ∧ termR w.1 w.2.1 Y = aR ∧
          G w.1) ∧ w.2.2 ∈ outL w.1 w.2.1 X Y i' j then W2 q B w.1 w.2.1 X Y else 0) ≤
        TT q B i' j * (if (DistinctEnds (swL u w).1 (swL u w).2.1 ∧
          termL (swL u w).2.1 X = Function.update aL u i' ∧
          termR (swL u w).1 (swL u w).2.1 Y = aR ∧ G' (swL u w).1) ∧
          (swL u w).2.2 ∈ outL (swL u w).1 (swL u w).2.1 X Y i j then
            W2 q B (swL u w).1 (swL u w).2.1 X Y else 0) := by
    rintro ⟨σ, e, s'⟩
    show TT q B i j * (if (DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ) ∧
          s' ∈ outL σ e X Y i' j then W2 q B σ e X Y else 0) ≤
        TT q B i' j * (if (DistinctEnds (σ * Equiv.swap (e u) s') (Function.update e u s') ∧
          termL (Function.update e u s') X = Function.update aL u i' ∧
          termR (σ * Equiv.swap (e u) s') (Function.update e u s') Y = aR ∧
          G' (σ * Equiv.swap (e u) s')) ∧
          e u ∈ outL (σ * Equiv.swap (e u) s') (Function.update e u s') X Y i j then
            W2 q B (σ * Equiv.swap (e u) s') (Function.update e u s') X Y else 0)
    by_cases hc : (DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ) ∧
        s' ∈ outL σ e X Y i' j
    · obtain ⟨⟨hD, hL, hR, hGσ⟩, hout⟩ := hc
      simp only [outL, mem_filter, mem_univ, true_and] at hout
      obtain ⟨hs', hX, hY⟩ := hout
      have hi' : X (e u).1 = i := by rw [← hi, ← hL]; rfl
      rw [if_pos ⟨⟨hD, hL, hR, hGσ⟩, mem_filter.2 ⟨mem_univ _, hs', hX, hY⟩⟩]
      rw [if_pos ⟨⟨swL_D σ e u s' hD hs', by rw [swL_termL e u s' X hX, hL],
        by rw [swL_termR σ e u s' hD hs', hR], hG _ _ _ hGσ⟩,
        swL_out σ e u s' hD hs' X Y hi' hY⟩]
      have := swL_W2 (B := B) σ e u s' hD hs' X Y hi' hX hY
      linarith
    · rw [if_neg hc, mul_zero]
      refine mul_nonneg (TT_nonneg hB _ _) ?_
      split_ifs
      · exact W2_nonneg hB _ _ _ _
      · exact le_rfl
  have := key (swL u z)
  rwa [swL_involutive u z] at this

/-- **Right switch inequality.** -/
theorem switchR_le (hB : 0 ≤ B) (u : Fin m) {i j j' : Fin q × Fin q}
    {aL aR : Fin m → Fin q × Fin q} (hj : aR u = j) (X Y : Fin n → Fin q × Fin q)
    (G G' : Cfg n (d + 1) → Prop) [DecidablePred G] [DecidablePred G']
    (hG : ∀ σ a b, G σ → G' (σ * Equiv.swap a b)) :
    TT q B i j * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        (if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ then
          W2 q B σ e X Y * #(outR σ e X Y i j') else 0) ≤
      TT q B i j' * ∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        (if DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = Function.update aR u j' ∧
            G' σ then W2 q B σ e X Y * #(outR σ e X Y i j) else 0) := by
  rw [sum_card_eq (fun σ e => DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ)
      (fun σ e => W2 q B σ e X Y) (fun σ e => outR σ e X Y i j'),
    sum_card_eq (fun σ e => DistinctEnds σ e ∧ termL e X = aL ∧
      termR σ e Y = Function.update aR u j' ∧ G' σ) (fun σ e => W2 q B σ e X Y)
      (fun σ e => outR σ e X Y i j),
    mul_sum, mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (swR_involutive u))]
  refine sum_le_sum fun z _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  have key : ∀ w : Cfg n (d + 1) × (Fin m → Fin n × Fin (d + 1)) × (Fin n × Fin (d + 1)),
      TT q B i j * (if (DistinctEnds w.1 w.2.1 ∧ termL w.2.1 X = aL ∧ termR w.1 w.2.1 Y = aR ∧
          G w.1) ∧ w.2.2 ∈ outR w.1 w.2.1 X Y i j' then W2 q B w.1 w.2.1 X Y else 0) ≤
        TT q B i j' * (if (DistinctEnds (swR u w).1 (swR u w).2.1 ∧
          termL (swR u w).2.1 X = aL ∧
          termR (swR u w).1 (swR u w).2.1 Y = Function.update aR u j' ∧ G' (swR u w).1) ∧
          (swR u w).2.2 ∈ outR (swR u w).1 (swR u w).2.1 X Y i j then
            W2 q B (swR u w).1 (swR u w).2.1 X Y else 0) := by
    rintro ⟨σ, e, s'⟩
    show TT q B i j * (if (DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ) ∧
          s' ∈ outR σ e X Y i j' then W2 q B σ e X Y else 0) ≤
        TT q B i j' * (if (DistinctEnds (σ * Equiv.swap (e u) s') e ∧ termL e X = aL ∧
          termR (σ * Equiv.swap (e u) s') e Y = Function.update aR u j' ∧
          G' (σ * Equiv.swap (e u) s')) ∧ s' ∈ outR (σ * Equiv.swap (e u) s') e X Y i j then
            W2 q B (σ * Equiv.swap (e u) s') e X Y else 0)
    by_cases hc : (DistinctEnds σ e ∧ termL e X = aL ∧ termR σ e Y = aR ∧ G σ) ∧
        s' ∈ outR σ e X Y i j'
    · obtain ⟨⟨hD, hL, hR, hGσ⟩, hout⟩ := hc
      simp only [outR, mem_filter, mem_univ, true_and] at hout
      obtain ⟨hs', hX, hY⟩ := hout
      have hj' : Y (σ (e u)).1 = j := by rw [← hj, ← hR]; rfl
      rw [if_pos ⟨⟨hD, hL, hR, hGσ⟩, mem_filter.2 ⟨mem_univ _, hs', hX, hY⟩⟩]
      rw [if_pos ⟨⟨swR_D σ e u s' hD hs', hL, by rw [swR_termR σ e u s' hD hs' Y hY, hR],
        hG _ _ _ hGσ⟩, swR_out σ e u s' hD hs' X Y hX hj'⟩]
      have := swR_W2 (B := B) σ e u s' hD hs' X Y hX hY hj'
      linarith
    · rw [if_neg hc, mul_zero]
      refine mul_nonneg (TT_nonneg hB _ _) ?_
      split_ifs
      · exact W2_nonneg hB _ _ _ _
      · exact le_rfl
  have := key (swR u z)
  rwa [swR_involutive u z] at this

/-! ### Counting witnesses and the table change -/

theorem card_portL_stubs (e : Fin m → Fin n × Fin (d + 1)) :
    #(univ.filter fun s : Fin n × Fin (d + 1) => s.1 ∈ Set.range (portL e)) ≤ m * (d + 1) := by
  calc #(univ.filter fun s : Fin n × Fin (d + 1) => s.1 ∈ Set.range (portL e))
      ≤ #((univ : Finset (Fin m)).biUnion fun u =>
          univ.filter fun s : Fin n × Fin (d + 1) => s.1 = portL e u) := by
        refine card_le_card fun s hs => ?_
        obtain ⟨u, hu⟩ := (mem_filter.1 hs).2
        exact mem_biUnion.2 ⟨u, mem_univ u, mem_filter.2 ⟨mem_univ s, hu.symm⟩⟩
    _ ≤ ∑ u : Fin m, #(univ.filter fun s : Fin n × Fin (d + 1) => s.1 = portL e u) :=
        card_biUnion_le
    _ = m * (d + 1) := by
        simp only [card_leftFiber, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem card_portR_stubs (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1)) :
    #(univ.filter fun s : Fin n × Fin (d + 1) => (σ s).1 ∈ Set.range (portR σ e)) ≤
      m * (d + 1) := by
  calc #(univ.filter fun s : Fin n × Fin (d + 1) => (σ s).1 ∈ Set.range (portR σ e))
      ≤ #((univ : Finset (Fin m)).biUnion fun u =>
          univ.filter fun s : Fin n × Fin (d + 1) => (σ s).1 = portR σ e u) := by
        refine card_le_card fun s hs => ?_
        obtain ⟨u, hu⟩ := (mem_filter.1 hs).2
        exact mem_biUnion.2 ⟨u, mem_univ u, mem_filter.2 ⟨mem_univ s, hu.symm⟩⟩
    _ ≤ ∑ u : Fin m, #(univ.filter fun s : Fin n × Fin (d + 1) => (σ s).1 = portR σ e u) :=
        card_biUnion_le
    _ = m * (d + 1) := by
        simp only [card_rightFiber, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem card_outL_ge (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) (i' j : Fin q × Fin q) :
    (typ X Y σ i' j : ℝ) - m * (d + 1) ≤ #(outL σ e X Y i' j) := by
  have h1 : typ X Y σ i' j ≤ #(outL σ e X Y i' j) +
      #(univ.filter fun s : Fin n × Fin (d + 1) => s.1 ∈ Set.range (portL e)) := by
    rw [typ_apply]
    refine (card_le_card fun s hs => ?_).trans (card_union_le _ _)
    obtain ⟨-, hX, hY⟩ := mem_filter.1 hs
    by_cases hp : s.1 ∈ Set.range (portL e)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ s, hp⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ s, hp, hX, hY⟩)
  have h2 := card_portL_stubs (n := n) (d := d) e
  have h3 : (typ X Y σ i' j : ℝ) ≤ #(outL σ e X Y i' j) + (m * (d + 1) : ℕ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h3
  linarith

theorem card_outL_le (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) (i j : Fin q × Fin q) :
    #(outL σ e X Y i j) ≤ typ X Y σ i j := by
  rw [typ_apply]
  exact card_le_card fun s hs => by
    obtain ⟨-, -, hX, hY⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_univ s, hX, hY⟩

theorem card_outR_ge (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) (i j' : Fin q × Fin q) :
    (typ X Y σ i j' : ℝ) - m * (d + 1) ≤ #(outR σ e X Y i j') := by
  have h1 : typ X Y σ i j' ≤ #(outR σ e X Y i j') +
      #(univ.filter fun s : Fin n × Fin (d + 1) => (σ s).1 ∈ Set.range (portR σ e)) := by
    rw [typ_apply]
    refine (card_le_card fun s hs => ?_).trans (card_union_le _ _)
    obtain ⟨-, hX, hY⟩ := mem_filter.1 hs
    by_cases hp : (σ s).1 ∈ Set.range (portR σ e)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ s, hp⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ s, hp, hX, hY⟩)
  have h2 := card_portR_stubs σ e
  have h3 : (typ X Y σ i j' : ℝ) ≤ #(outR σ e X Y i j') + (m * (d + 1) : ℕ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h3
  linarith

theorem card_outR_le (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) (i j : Fin q × Fin q) :
    #(outR σ e X Y i j) ≤ typ X Y σ i j := by
  rw [typ_apply]
  exact card_le_card fun s hs => by
    obtain ⟨-, -, hX, hY⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_univ s, hX, hY⟩

theorem card_filter_le_add_two {α : Type*} [Fintype α] [DecidableEq α] (p p' : α → Prop)
    [DecidablePred p] [DecidablePred p'] (a b : α) (h : ∀ x, x ≠ a → x ≠ b → (p x ↔ p' x)) :
    #(univ.filter p) ≤ #(univ.filter p') + 2 := by
  calc #(univ.filter p) ≤ #(univ.filter p' ∪ {a, b}) := by
        refine card_le_card fun x hx => ?_
        by_cases ha : x = a
        · exact mem_union_right _ (by simp [ha])
        by_cases hb : x = b
        · exact mem_union_right _ (by simp [hb])
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ x, (h x ha hb).1 (mem_filter.1 hx).2⟩)
    _ ≤ #(univ.filter p') + #({a, b} : Finset α) := card_union_le _ _
    _ ≤ #(univ.filter p') + 2 := Nat.add_le_add_left card_le_two _

/-- A transposition changes every entry of the empirical edge table by at most `2/(nΔ)`. -/
theorem dist_edgeTable_swap (σ : Cfg n (d + 1)) (a b : Fin n × Fin (d + 1))
    (X Y : Fin n → Fin q × Fin q) :
    dist (edgeTable (σ * Equiv.swap a b) X Y) (edgeTable σ X Y) ≤
      2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
  rw [edgeTable_eq_typeTable, edgeTable_eq_typeTable]
  refine dist_le_of_entry (by positivity) fun i j => ?_
  have hagree : ∀ x, x ≠ a → x ≠ b → ((X x.1 = i ∧ Y ((σ * Equiv.swap a b) x).1 = j) ↔
      (X x.1 = i ∧ Y (σ x).1 = j)) := by
    intro x ha hb; rw [mul_swap_apply_of_ne σ ha hb]
  have h1 := card_filter_le_add_two _ _ a b hagree
  have h2 := card_filter_le_add_two _ _ a b fun x ha hb => (hagree x ha hb).symm
  rw [← typ_apply, ← typ_apply] at h1 h2
  have hc : |(typ X Y (σ * Equiv.swap a b) i j : ℝ) - typ X Y σ i j| ≤ 2 := by
    rw [abs_le]; constructor
    · have : (typ X Y σ i j : ℝ) ≤ typ X Y (σ * Equiv.swap a b) i j + 2 := by exact_mod_cast h2
      linarith
    · have : (typ X Y (σ * Equiv.swap a b) i j : ℝ) ≤ typ X Y σ i j + 2 := by exact_mod_cast h1
      linarith
  have hL : (0 : ℝ) ≤ (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by positivity
  simp only [typeTable]
  rw [← sub_div, abs_div, abs_of_nonneg hL]
  exact div_le_div_of_nonneg_right hc hL

end

end Potts.Hardness.Ports.AsymTerminal
