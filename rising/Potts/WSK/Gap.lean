import Potts.WSK.Compare
import Potts.Forest.FC
import Potts.Model.GapAux
import Potts.Prob.Poincare
import SpareOne.Connectivity
import SpareOne.Nonempty

/-! # Spectral gap of the classical zero-temperature WSK dynamics

Let `G` have maximum degree `Δ`, let `q ≥ Δ + 1`, `q ≥ 2` and `s = q - Δ`.
Let `F = gen G (range q) 1` be the unit-mass forest generator of the hard
instance `G` with lists `range q` (the averaged generator with all edges hard,
`β = 0`, `λ = 0`).

1. *Coercivity* (`unit_curvature`): every site has list spare
   `q - deg i ≥ s`, so the signed forest curvature `Potts.fc` at generic masses
   below `1` and continuity in the masses give `s ⟨f, F f⟩ ≤ 2 ‖F f‖²`.
2. *Kernel* (`gen_ker`): zero energy forces invariance under every single
   active tree flip (`Potts.gen_kernel`); every `TreeFlip` between proper
   colorings is such a flip (`treeFlip_eq_flip`), and with one spare color the
   tree-flip graph on proper colorings is connected
   (`SpareOne.constant_on_colorings`). Note that single-vertex recolorings alone
   do not connect the proper `(Δ+1)`-colorings (complete graphs are frozen);
   whole-tree flips are needed.
3. *Poincaré* (`forest_poincare`): `Potts.poincare_of_gap` gives
   `s Var f ≤ 2 ⟨f, F f⟩` (counting measure, unnormalized variance).
4. *Comparison* (`Potts.WSK.gen_energy_le`, `wsk_dirichlet`):
   `⟨f, F f⟩ ≤ Σ_{a<b<q} ⟨f, (I - A_{ab}) f⟩ = C(q,2) ⟨f, (I - P) f⟩`.

Hence `gap(P) ≥ s / (2 C(q,2)) = (q - Δ) / (q (q - 1))` (`wsk_gap`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Coercivity at unit masses -/

/-- `s ⟨f, F f⟩ ≤ 2 ‖F f‖²` in counting measure for the unit-mass forest generator,
whenever `0 ≤ s ≤ |L_i| - deg_H i` at every site. -/
theorem unit_curvature (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : ∀ i, s ≤ Potts.spare H L i) (f : (V → ℕ) → ℝ) :
    s * ∑ x ∈ Ω H L, f x * Potts.gen H L (fun _ => 1) f x ≤
      2 * ∑ x ∈ Ω H L, Potts.gen H L (fun _ => 1) f x ^ 2 := by
  have hw : ∀ i : V, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hwS := Potts.mem_closure_generic_below hw
  have hSP : {u : V → ℝ | (∀ i, 0 < u i ∧ u i < (fun _ => (1 : ℝ)) i) ∧
      Endpoint.Palette.Generic u} ⊆ {u | ∀ i, 0 < u i} := fun u hu i => (hu.1 i).1
  have hwP : (fun _ => (1 : ℝ)) ∈ {u : V → ℝ | ∀ i, 0 < u i} := hw
  have hc1 : ContinuousWithinAt (fun u => s * ∑ x ∈ Ω H L, f x * Potts.gen H L u f x)
      {u : V → ℝ | (∀ i, 0 < u i ∧ u i < (fun _ => (1 : ℝ)) i) ∧ Endpoint.Palette.Generic u}
      (fun _ => 1) :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      continuousOn_const.mul (Potts.continuousOn_gen H L f x))).continuousWithinAt hwP).mono hSP
  have hc2 : ContinuousWithinAt (fun u => 2 * ∑ x ∈ Ω H L, Potts.gen H L u f x ^ 2)
      {u : V → ℝ | (∀ i, 0 < u i ∧ u i < (fun _ => (1 : ℝ)) i) ∧ Endpoint.Palette.Generic u}
      (fun _ => 1) :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      (Potts.continuousOn_gen H L f x).pow 2)).continuousWithinAt hwP).mono hSP
  refine ContinuousWithinAt.closure_le (f := fun u => s * ∑ x ∈ Ω H L, f x * Potts.gen H L u f x)
    (g := fun u => 2 * ∑ x ∈ Ω H L, Potts.gen H L u f x ^ 2) hwS hc1 hc2 ?_
  rintro u ⟨hu, hg⟩
  have hupos : ∀ i, 0 < u i := fun i => (hu i).1
  show s * ∑ x ∈ Ω H L, f x * Potts.gen H L u f x ≤ 2 * ∑ x ∈ Ω H L, Potts.gen H L u f x ^ 2
  rw [Potts.gen_energy H L hupos hg f, mul_sum]
  refine le_trans ?_ (Potts.fc H L hupos hg f)
  refine sum_le_sum fun i _ => ?_
  have hJ := Potts.J_nonneg H L u f i
  have hu1 : u i < 1 := (hu i).2
  have hle : s * u i ≤ Potts.spare H L i := by
    have : s * u i ≤ s * 1 := mul_le_mul_of_nonneg_left hu1.le hs0
    linarith [hs i]
  calc s * (u i * Potts.J H L u f i) = (s * u i) * Potts.J H L u f i := by ring
    _ ≤ Potts.spare H L i * Potts.J H L u f i := mul_le_mul_of_nonneg_right hle hJ

/-! ### Linearity and locality of the generator -/

theorem gen_add' (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    (f g : (V → ℕ) → ℝ) (x : V → ℕ) :
    Potts.gen H L w (f + g) x = Potts.gen H L w f x + Potts.gen H L w g x := by
  unfold Potts.gen Potts.pairOp Potts.hat
  simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]

theorem gen_smul' (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    (c : ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    Potts.gen H L w (c • f) x = c * Potts.gen H L w f x := by
  unfold Potts.gen Potts.pairOp Potts.hat
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem gen_local (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (w : V → ℝ)
    {f g : (V → ℕ) → ℝ} (hfg : ∀ x ∈ Ω H L, f x = g x) {x : V → ℕ} (hx : x ∈ Ω H L) :
    Potts.gen H L w f x = Potts.gen H L w g x := by
  unfold Potts.gen Potts.pairOp Potts.hat
  refine sum_congr rfl fun p _ => sum_congr rfl fun S _ => ?_
  congr 2
  exact sum_congr rfl fun T hT => by rw [hfg _ (Potts.flip_mem hx (mem_powerset.mp hT))]

/-! ### The kernel of the forest energy -/

variable {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

theorem mem_changed {x y : V → ℕ} {i : V} :
    i ∈ Endpoint.Pinning.changed univ x y ↔ x i ≠ y i := by
  simp [Endpoint.Pinning.changed]

/-- A tree flip between proper `q`-colorings is the flip of one active tree. -/
theorem treeFlip_eq_flip {x y : V → ℕ} (hx : x ∈ Ω G (unifList q)) (hy : y ∈ Ω G (unifList q))
    (h : Endpoint.Pinning.TreeFlip G univ x y) :
    ∃ a b : ℕ, ∃ D : Finset V, D ∈ Potts.trees G (unifList q) x a b ∧
      Potts.flip x a b {D} = y := by
  set D := Endpoint.Pinning.changed univ x y with hDdef
  obtain ⟨i, hi⟩ : D.Nonempty := by
    obtain ⟨i, hi⟩ := h.1.connected.nonempty
    exact ⟨i, hi⟩
  have hxp := (mem_Ω_iff _ _ _).mp hx
  have hyp := (mem_Ω_iff _ _ _).mp hy
  have hpair : ∀ j ∈ D, (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i) :=
    fun j hj => h.2 i hi j hj
  have hne : x i ≠ y i := mem_changed.mp hi
  refine ⟨x i, y i, D, CubeCalc.mem_trees_of_active ⟨subset_univ _, h.1, ?_, ?_⟩, ?_⟩
  · intro j hj
    have hxi : x i ∈ unifList (V := V) q j := by
      have := hxp.1 i
      simpa [unifList] using this
    have hyi : y i ∈ unifList (V := V) q j := by
      have := hyp.1 i
      simpa [unifList] using this
    refine ⟨?_, hxi, hyi⟩
    rcases hpair j hj with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  · intro i' hi' j hij hj
    by_contra hjD
    have hxy : x j = y j := by
      by_contra hne'
      exact hjD (mem_changed.mpr hne')
    have hx' := hxp.2 i' j hij
    have hy' := hyp.2 i' j hij
    rcases hpair i' hi' with h1 | h1 <;> omega
  · funext j
    rw [CubeCalc.flip_apply]
    by_cases hj : j ∈ D
    · rw [if_pos ⟨D, mem_singleton_self D, hj⟩]
      rcases hpair j hj with h1 | h1
      · rw [h1.1, h1.2, Equiv.swap_apply_left]
      · rw [h1.1, h1.2, Equiv.swap_apply_right]
    · rw [if_neg (by simpa using hj)]
      by_contra hne'
      exact hj (mem_changed.mpr hne')

theorem degree_add_one_le (hq : G.maxDegree + 1 ≤ q) (i : V) :
    G.degree i + 1 ≤ (unifList (V := V) q i).card := by
  rw [unifList, card_range]
  exact (Nat.add_le_add_right (G.degree_le_maxDegree i) 1).trans hq

/-- Proper `q`-colorings exist when `q ≥ Δ + 1` (greedy coloring). -/
theorem wsk_Ω_nonempty (hq : G.maxDegree + 1 ≤ q) : (Ω G (unifList q)).Nonempty :=
  SpareOne.nonempty (degree_add_one_le hq)

/-- Zero forest energy forces constancy on proper `q`-colorings, `q ≥ Δ + 1`. -/
theorem gen_ker (hq : G.maxDegree + 1 ≤ q) {f : (V → ℕ) → ℝ}
    (h0 : ∑ x ∈ Ω G (unifList q), f x * Potts.gen G (unifList q) (fun _ => 1) f x = 0) :
    ∃ c, ∀ x ∈ Ω G (unifList q), f x = c := by
  have hinv : ∀ x ∈ Ω G (unifList q), ∀ y ∈ Ω G (unifList q),
      Endpoint.Pinning.TreeFlip G univ x y → f x = f y := by
    intro x hx y hy h
    obtain ⟨a, b, D, hD, rfl⟩ := treeFlip_eq_flip hx hy h
    exact (Potts.gen_kernel G (unifList q) (fun _ => one_pos) h0 hx hD).symm
  obtain ⟨x₀, hx₀⟩ := wsk_Ω_nonempty hq
  exact ⟨f x₀, fun x hx =>
    SpareOne.constant_on_colorings (degree_add_one_le hq) f hinv hx hx₀⟩

/-! ### Poincaré inequality and the gap -/

/-- `s Var f ≤ 2 ⟨f, F f⟩` in counting measure (unnormalized variance), `s = q - Δ`. -/
theorem forest_poincare (hq : G.maxDegree + 1 ≤ q) (f : (V → ℕ) → ℝ) :
    ((q : ℝ) - G.maxDegree) *
        (∑ x ∈ Ω G (unifList q), 1 * f x ^ 2 -
          (∑ x ∈ Ω G (unifList q), 1 * f x) ^ 2 / ∑ _x ∈ Ω G (unifList q), (1 : ℝ)) ≤
      2 * ∑ x ∈ Ω G (unifList q), f x * Potts.gen G (unifList q) (fun _ => 1) f x := by
  have hs : (0 : ℝ) < (q : ℝ) - G.maxDegree := by
    have : ((G.maxDegree + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    push_cast at this
    linarith
  have hsp : ∀ i, (q : ℝ) - G.maxDegree ≤ Potts.spare G (unifList q) i := by
    intro i
    unfold Potts.spare
    rw [unifList, card_range]
    have : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree i
    linarith
  refine Potts.poincare_of_gap (Ω G (unifList q)) (fun _ => 1) (fun _ _ => one_pos)
    (fun f x => Potts.gen G (unifList q) (fun _ => 1) f x)
    (fun f g x => gen_add' G _ _ f g x) (fun c f x => gen_smul' G _ _ c f x)
    (fun f g hfg x hx => gen_local G _ _ hfg hx)
    (fun f g => Potts.gen_symm G _ _ f g) (fun f => Potts.gen_energy_nonneg G _ (fun _ => one_pos) f)
    (fun f h0 => gen_ker hq h0) hs ?_ f
  intro g
  simpa only [div_one] using unit_curvature G (unifList q) hs.le hsp g

/-- **Spectral gap of the zero-temperature WSK dynamics**: for every finite simple
graph and `q ≥ Δ + 1`, `q ≥ 2`, the gap is at least `(q - Δ) / (q (q - 1))`. -/
theorem wsk_gap (hq : G.maxDegree + 1 ≤ q) (hq2 : 2 ≤ q) :
    HasChainGap (Ω G (unifList q)) (wskKernel G q)
      (((q : ℝ) - G.maxDegree) / ((q : ℝ) * ((q : ℝ) - 1))) := by
  intro f
  have hne := wsk_Ω_nonempty hq
  set N : ℝ := ((Ω G (unifList q)).card : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr hne.card_pos
  set s : ℝ := (q : ℝ) - G.maxDegree with hsdef
  have hs : 0 < s := by
    have : ((G.maxDegree + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    push_cast at this
    linarith
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqq : 0 < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  set W : ℝ := ∑ x ∈ Ω G (unifList q),
    f x * (f x - markovApply (Ω G (unifList q)) (wskKernel G q) f x) with hW
  set V0 : ℝ := ∑ x ∈ Ω G (unifList q), f x ^ 2 - (∑ x ∈ Ω G (unifList q), f x) ^ 2 / N
    with hV0
  have hP := forest_poincare hq f
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hP
  have hE := gen_energy_le (G := G) (q := q) f
  have hD := wsk_dirichlet (G := G) hq2 f
  have hC : (q.choose 2 : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ q
  -- `s V0 ≤ q (q - 1) W`.
  have key : s * V0 ≤ ((q : ℝ) * ((q : ℝ) - 1)) * W := by
    have h1 : s * V0 ≤ 2 * ∑ p ∈ wskPairs q, ∑ x ∈ Ω G (unifList q),
        f x * (f x - pairAvg G p.1 p.2 f x) := by
      rw [hV0, hN]
      linarith
    rw [← hD, hC] at h1
    linarith
  have hvar : finVar (Ω G (unifList q)) f = V0 / N := by
    rw [finVar_eq_sub_sq _ hne]
    unfold finNormSq finInner finE
    rw [hV0]
    field_simp
    ring
  have hinner : finInner (Ω G (unifList q)) f
      (fun x => f x - markovApply (Ω G (unifList q)) (wskKernel G q) f x) = W / N := rfl
  rw [hvar, hinner]
  calc s / ((q : ℝ) * ((q : ℝ) - 1)) * (V0 / N) = s * V0 / ((q : ℝ) * ((q : ℝ) - 1)) / N := by
        ring
    _ ≤ ((q : ℝ) * ((q : ℝ) - 1)) * W / ((q : ℝ) * ((q : ℝ) - 1)) / N := by gcongr
    _ = W / N := by rw [mul_div_cancel_left₀ _ hqq.ne']

end

end Potts.WSK
