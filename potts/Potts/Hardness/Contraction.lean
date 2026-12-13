import Potts.Hardness.Edges
import Potts.Hardness.NegDef

/-!
# Tensor contraction, the entrywise error bound and the ideal contraction (7)

CUT.md, "Physical graph and score", second paragraph; 01 §5, (7).

Summing a physical configuration first over its values on the ports gives the tensor
contraction `Z_{H(D)} = Σ_τ (∏_v W_{H_{deg v}}(τ_v)) · conn(τ)`, where `τ` assigns an
ordered spin pair (left port, right port) to every incidence and `conn` is the product of
the interactions across the new edges. All terms are nonnegative, so the entrywise bounds
`e^{±ε}` of the port estimate cost at most `e^{±ε N}` over `N` logical vertices. In the
ideal tensor the incidence sums factor over logical edges, and each logical edge between
phases `s, t` contributes `(x_sᵀ K x_t)(y_sᵀ K y_t)/(c_s c_t) = exp A(s,t)`, also on
loops; this is (7).
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {Λ E : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
variable {q : ℕ}

/-- The terminal array of the gadget at `v` read off an incidence array `τ`. -/
def loc (ends : E → Λ × Λ) (v : Λ) (τ : E × Bool → Fin q × Fin q) :
    Fin (ldeg ends v) → Fin q × Fin q :=
  fun j => τ ((incEquiv ends).symm ⟨v, j⟩)

/-- The interactions across the new edges, for an incidence array `τ`. -/
def conn (B : ℝ) (τ : E × Bool → Fin q × Fin q) : ℝ :=
  ∏ ℓ, K B (τ (ℓ, false)).1 (τ (ℓ, true)).1 * K B (τ (ℓ, false)).2 (τ (ℓ, true)).2

theorem conn_nonneg {B : ℝ} (hB : 0 ≤ B) (τ : E × Bool → Fin q × Fin q) :
    0 ≤ conn B τ :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (K_nonneg hB _ _) (K_nonneg hB _ _)

/-- The ideal contraction `Σ_τ (∏_v T_{deg v}(τ_v)) conn(τ)`. -/
def ideal (P : PhaseData q) (B : ℝ) (ends : E → Λ × Λ) : ℝ :=
  ∑ τ : E × Bool → Fin q × Fin q, (∏ v, P.T B (ldeg ends v) (loc ends v τ)) * conn B τ

/-! ### Helper lemmas for the contraction -/

namespace Contr

/-- Sums over `univ` do not depend on the `Fintype` instance. -/
theorem sum_univ_congr {α β : Type*} [AddCommMonoid β] {i1 i2 : Fintype α} {f g : α → β}
    (h : ∀ x, f x = g x) :
    @Finset.sum α β _ (@Finset.univ α i1) f = @Finset.sum α β _ (@Finset.univ α i2) g := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  exact Finset.sum_congr rfl fun x _ => h x

/-- Reindexing a sum over `univ` along an equivalence, for arbitrary `Fintype` instances. -/
theorem sum_univ_equiv {α γ β : Type*} [AddCommMonoid β] {i1 : Fintype α} {i2 : Fintype γ}
    (e : α ≃ γ) {f : α → β} {g : γ → β} (h : ∀ x, f x = g (e x)) :
    @Finset.sum α β _ (@Finset.univ α i1) f = @Finset.sum γ β _ (@Finset.univ γ i2) g :=
  Fintype.sum_equiv e f g h

theorem edgeK_eq_ite (B : ℝ) {V : Type*} (x : V → Fin q) (e : Sym2 V) :
    edgeK B x e = if monoB x e = true then B else 1 := by
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : x a = x b
    · simp [edgeK_mk, monoB, K, hab]
    · simp [edgeK_mk, monoB, K, hab]

/-- The product form of the weight agrees with `B ^ monoCount`. -/
theorem weight_eq_pow (B : ℝ) {V : Type*} [Fintype V] (H : SimpleGraph V) (x : V → Fin q) :
    weight B H x = B ^ monoCount H x := by
  unfold weight monoCount
  rw [Finset.prod_congr rfl (fun e _ => edgeK_eq_ite B x e), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]

theorem pottsZ_eq_sum_weight (q : ℕ) (B : ℝ) {V : Type*} [Fintype V] (H : SimpleGraph V) :
    pottsZ q B H = ∑ x : V → Fin q, weight B H x := by
  unfold pottsZ
  exact Finset.sum_congr rfl fun x _ => (weight_eq_pow B H x).symm

/-- The ordered port spins (left port, right port) of every incidence under a physical
configuration. -/
def portSpins {Δ M : ℕ} (Γ : Gadgets Δ M) (ends : E → Λ × Λ) (X : Λ × Fin Γ.g → Fin q) :
    E × Bool → Fin q × Fin q :=
  fun i => (X (Γ.port ends i false), X (Γ.port ends i true))

omit [Fintype Λ] [DecidableEq E] in
theorem port_incEquiv_symm {Δ M : ℕ} (Γ : Gadgets Δ M) (ends : E → Λ × Λ)
    (p : Σ v : Λ, Fin (ldeg ends v)) (σ : Bool) :
    Γ.port ends ((incEquiv ends).symm p) σ = Γ.sitePort ends p σ := by
  rw [Gadgets.port, Equiv.apply_symm_apply]

omit [Fintype Λ] [DecidableEq E] in
/-- A configuration of all gadget copies matches the terminal arrays `loc v τ` iff `τ` is
its array of port spins. -/
theorem match_iff {Δ M : ℕ} (Γ : Gadgets Δ M) (ends : E → Λ × Λ)
    (τ : E × Bool → Fin q × Fin q) (Y : Λ → Fin Γ.g → Fin q) :
    (∀ v, ∀ u, Y v (Γ.L (ldeg ends v) u) = (loc ends v τ u).1 ∧
        Y v (Γ.R (ldeg ends v) u) = (loc ends v τ u).2) ↔
      τ = portSpins Γ ends (Function.uncurry Y) := by
  constructor
  · intro h
    funext i
    have h1 := h (incEquiv ends i).1 (incEquiv ends i).2
    simp only [loc, Sigma.eta, Equiv.symm_apply_apply] at h1
    exact Prod.ext h1.1.symm h1.2.symm
  · rintro rfl v u
    simp only [loc, portSpins, Function.uncurry, port_incEquiv_symm]
    exact ⟨rfl, rfl⟩

/-- The product of the terminal partition sums, expanded over physical configurations. -/
theorem prod_termW {Δ M : ℕ} (Γ : Gadgets Δ M) (ends : E → Λ × Λ) (B : ℝ)
    (τ : E × Bool → Fin q × Fin q) :
    ∏ v, termW B (Γ.gadget (ldeg ends v)) (Γ.L (ldeg ends v)) (Γ.R (ldeg ends v))
        (loc ends v τ) =
      ∑ X : Λ × Fin Γ.g → Fin q, if τ = portSpins Γ ends X then
        ∏ v, weight B (Γ.gadget (ldeg ends v)) (fun a => X (v, a)) else 0 := by
  unfold termW
  rw [Finset.prod_univ_sum]
  simp only [Fintype.prod_ite_zero]
  refine Finset.sum_equiv (Equiv.curry Λ (Fin Γ.g) (Fin q)).symm (fun Y => by simp)
    (fun Y _ => ?_)
  have hm := match_iff Γ ends τ Y
  split_ifs <;> first
    | rfl
    | (exfalso; rename_i ha hb; exact hb (hm.1 ha))
    | (exfalso; rename_i ha hb; exact ha (hm.2 hb))

omit [Fintype Λ] [DecidableEq E] in
theorem conn_portSpins {Δ M : ℕ} (Γ : Gadgets Δ M) (ends : E → Λ × Λ) (B : ℝ)
    (X : Λ × Fin Γ.g → Fin q) :
    conn B (portSpins Γ ends X) =
      ∏ ℓ, ∏ σ : Bool, K B (X (Γ.port ends (ℓ, false) σ)) (X (Γ.port ends (ℓ, true) σ)) := by
  unfold conn
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [Fintype.prod_bool]
  exact mul_comm _ _

theorem Tterm_pos (P : PhaseData q) {B : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B) (m : ℕ) (s : Fin P.n)
    (τ : Fin m → Fin q × Fin q) : 0 < P.Tterm B m s τ :=
  mul_pos (mul_pos (P.lam_pos s) (pow_pos (inv_pos.2 (P.c_pos hq hB s)) _))
    (Finset.prod_pos fun _ _ => mul_pos (P.x_pos s _) (P.y_pos s _))

/-- Scaling every factor of the ideal contraction by `a` and `Z`. -/
theorem sum_scaled (P : PhaseData q) (B : ℝ) (ends : E → Λ × Λ) (a Z : ℝ) :
    ∑ τ : E × Bool → Fin q × Fin q,
        (∏ v, (a * P.T B (ldeg ends v) (loc ends v τ) * Z)) * conn B τ =
      a ^ Fintype.card Λ * ideal P B ends * Z ^ Fintype.card Λ := by
  unfold ideal
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ]
  ring

/-- The weight of the incidence `i` carrying the spin pair `p` in the phase assignment `φ`:
`c_s⁻¹ x_s(p.1) y_s(p.2)` with `s` the phase of the owner of `i`. -/
def incW (P : PhaseData q) (B : ℝ) (ends : E → Λ × Λ) (φ : Λ → Fin P.n) (i : E × Bool)
    (p : Fin q × Fin q) : ℝ :=
  (P.c B (φ (owner ends i)))⁻¹ * (P.x (φ (owner ends i)) p.1 * P.y (φ (owner ends i)) p.2)

omit [Fintype Λ] [DecidableEq E] in
theorem owner_incEquiv_symm (ends : E → Λ × Λ) (p : Σ v : Λ, Fin (ldeg ends v)) :
    owner ends ((incEquiv ends).symm p) = p.1 := by
  rw [← incEquiv_fst, Equiv.apply_symm_apply]

omit [DecidableEq E] in
/-- The product of the phase terms over all logical vertices, regrouped by incidences. -/
theorem prod_Tterm (P : PhaseData q) (B : ℝ) (ends : E → Λ × Λ) (φ : Λ → Fin P.n)
    (τ : E × Bool → Fin q × Fin q) :
    ∏ v, P.Tterm B (ldeg ends v) (φ v) (loc ends v τ) =
      (∏ v, P.lam (φ v)) * ∏ i, incW P B ends φ i (τ i) := by
  have h1 : ∀ v, P.Tterm B (ldeg ends v) (φ v) (loc ends v τ) =
      P.lam (φ v) * ∏ u : Fin (ldeg ends v),
        incW P B ends φ ((incEquiv ends).symm ⟨v, u⟩) (τ ((incEquiv ends).symm ⟨v, u⟩)) := by
    intro v
    simp only [PhaseData.Tterm, incW, owner_incEquiv_symm, loc, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp (incEquiv ends).symm (fun i => incW P B ends φ i (τ i)),
    Fintype.prod_sigma]

/-- A sum over incidence arrays of a product over logical edges factors over the edges. -/
theorem sum_edge_factor {α : Type*} [Fintype α] (h : E → α → α → ℝ) :
    ∑ τ : E × Bool → α, ∏ ℓ, h ℓ (τ (ℓ, false)) (τ (ℓ, true)) = ∏ ℓ, ∑ a, ∑ b, h ℓ a b := by
  have h1 : ∀ ℓ, ∑ a, ∑ b, h ℓ a b = ∑ r : Bool → α, h ℓ (r false) (r true) := by
    intro ℓ
    rw [← Fintype.sum_prod_type']
    refine sum_univ_equiv (Equiv.boolArrowEquivProd α).symm fun x => ?_
    rfl
  rw [Finset.prod_congr rfl fun ℓ _ => h1 ℓ, Fintype.prod_sum]
  refine sum_univ_equiv (Equiv.curry E Bool α) fun τ => ?_
  rfl

theorem sum_prod_conn (B : ℝ) (g : E × Bool → Fin q × Fin q → ℝ) :
    ∑ τ : E × Bool → Fin q × Fin q, (∏ i, g i (τ i)) * conn B τ =
      ∏ ℓ, ∑ p : Fin q × Fin q, ∑ p' : Fin q × Fin q,
        g (ℓ, false) p * g (ℓ, true) p' * (K B p.1 p'.1 * K B p.2 p'.2) := by
  have h1 : ∀ τ : E × Bool → Fin q × Fin q, (∏ i, g i (τ i)) * conn B τ =
      ∏ ℓ, (g (ℓ, false) (τ (ℓ, false)) * g (ℓ, true) (τ (ℓ, true)) *
        (K B (τ (ℓ, false)).1 (τ (ℓ, true)).1 * K B (τ (ℓ, false)).2 (τ (ℓ, true)).2)) := by
    intro τ
    rw [Fintype.prod_prod_type, conn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Fintype.prod_bool]
    ring
  rw [Finset.sum_congr rfl fun τ _ => h1 τ]
  exact sum_edge_factor
    (fun ℓ p p' => g (ℓ, false) p * g (ℓ, true) p' * (K B p.1 p'.1 * K B p.2 p'.2))

/-- The contribution of one logical edge. -/
theorem edge_sum (B : ℝ) (cs ct : ℝ) (xs ys xt yt : Fin q → ℝ) :
    ∑ p : Fin q × Fin q, ∑ p' : Fin q × Fin q,
        cs * (xs p.1 * ys p.2) * (ct * (xt p'.1 * yt p'.2)) * (K B p.1 p'.1 * K B p.2 p'.2) =
      cs * ct * (kform B xs xt * kform B ys yt) := by
  simp only [kform, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem exp_A (P : PhaseData q) {B : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B) (s t : Fin P.n) :
    Real.exp (P.A B s t) =
      (P.c B s)⁻¹ * (P.c B t)⁻¹ * (kform B (P.x s) (P.x t) * kform B (P.y s) (P.y t)) := by
  unfold PhaseData.A
  rw [Real.exp_sub, Real.exp_sub, Real.exp_add,
    Real.exp_log (kform_pos hq hB (P.x_pos s) (P.x_sum s) (P.x_pos t) (P.x_sum t)),
    Real.exp_log (kform_pos hq hB (P.y_pos s) (P.y_sum s) (P.y_pos t) (P.y_sum t)),
    Real.exp_log (P.c_pos hq hB s), Real.exp_log (P.c_pos hq hB t)]
  ring

end Contr

namespace Gadgets

variable {Δ M : ℕ} (Γ : Gadgets Δ M) {ends : E → Λ × Λ}

/-- The tensor contraction identity. -/
theorem pottsZ_phys (hdeg : ∀ v, ldeg ends v ≤ M) (B : ℝ) :
    pottsZ q B (Γ.phys ends) =
      ∑ τ : E × Bool → Fin q × Fin q,
        (∏ v, termW B (Γ.gadget (ldeg ends v)) (Γ.L (ldeg ends v)) (Γ.R (ldeg ends v))
          (loc ends v τ)) * conn B τ := by
  simp only [Contr.prod_termW Γ ends B, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Contr.pottsZ_eq_sum_weight]
  refine Contr.sum_univ_congr fun X => ?_
  rw [Γ.weight_phys hdeg, Contr.conn_portSpins]

end Gadgets

namespace PortFamily

variable {Δ M : ℕ} {B ε : ℝ} {P : PhaseData q} (F : PortFamily q Δ B P M ε)
  {ends : E → Λ × Λ}

theorem pottsZ_nonneg (hB : 0 ≤ B) {V : Type*} [Fintype V] (H : SimpleGraph V) :
    0 ≤ pottsZ q B H :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hB _

theorem T_pos (hq : 2 ≤ q) (hB : 0 ≤ B) (m : ℕ) (τ : Fin m → Fin q × Fin q) :
    0 < P.T B m τ := by
  have hne : (Finset.univ : Finset (Fin P.n)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := P.lam) (by rw [P.lam_sum]; exact one_ne_zero)
  exact Finset.sum_pos (fun s _ => Contr.Tterm_pos P hq hB m s τ) hne

/-- The intact partition function `Z_{G_*}` is positive. -/
theorem pottsZ_G_pos (hq : 2 ≤ q) (hB : 0 ≤ B) : 0 < pottsZ q B F.G := by
  have h := (F.estimate 0 (Nat.zero_le _) Fin.elim0).1
  have hT : 0 < P.T B 0 Fin.elim0 := T_pos hq hB 0 Fin.elim0
  have hpos := lt_of_lt_of_le (mul_pos (Real.exp_pos (-ε)) hT) h
  rcases (pottsZ_nonneg (q := q) hB F.G).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, div_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- The entrywise error bound: the physical partition function is within `e^{±ε N}` of
`Z_{G_*}^N` times the ideal contraction (`N = |Λ|`). -/
theorem pottsZ_phys_bounds (hq : 2 ≤ q) (hB : 0 ≤ B) (hdeg : ∀ v, ldeg ends v ≤ M) :
    Real.exp (-(ε * Fintype.card Λ)) * ideal P B ends * pottsZ q B F.G ^ Fintype.card Λ ≤
        pottsZ q B (F.phys ends) ∧
      pottsZ q B (F.phys ends) ≤
        Real.exp (ε * Fintype.card Λ) * ideal P B ends * pottsZ q B F.G ^ Fintype.card Λ := by
  have hZ := F.pottsZ_G_pos hq hB
  have hW : ∀ v (σ : Fin (ldeg ends v) → Fin q × Fin q),
      Real.exp (-ε) * P.T B (ldeg ends v) σ * pottsZ q B F.G ≤
          termW B (F.toGadgets.gadget (ldeg ends v)) (F.L (ldeg ends v)) (F.R (ldeg ends v)) σ ∧
        termW B (F.toGadgets.gadget (ldeg ends v)) (F.L (ldeg ends v)) (F.R (ldeg ends v)) σ ≤
          Real.exp ε * P.T B (ldeg ends v) σ * pottsZ q B F.G := by
    intro v σ
    have h := F.estimate (ldeg ends v) (hdeg v) σ
    exact ⟨(le_div_iff₀ hZ).1 h.1, (div_le_iff₀ hZ).1 h.2⟩
  have hlow : ∀ v (σ : Fin (ldeg ends v) → Fin q × Fin q),
      0 ≤ Real.exp (-ε) * P.T B (ldeg ends v) σ * pottsZ q B F.G := fun v σ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (T_pos hq hB _ σ).le) hZ.le
  have hexp : ∀ t : ℝ, Real.exp (t * Fintype.card Λ) = Real.exp t ^ Fintype.card Λ := by
    intro t
    rw [← Real.exp_nat_mul, mul_comm]
  have hneg : -(ε * (Fintype.card Λ : ℝ)) = -ε * Fintype.card Λ := by ring
  rw [F.toGadgets.pottsZ_phys hdeg B, hneg, hexp, hexp, ← Contr.sum_scaled, ← Contr.sum_scaled]
  constructor
  · refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right ?_ (conn_nonneg hB τ)
    exact Finset.prod_le_prod (fun v _ => hlow v _) (fun v _ => (hW v _).1)
  · refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right ?_ (conn_nonneg hB τ)
    exact Finset.prod_le_prod (fun v _ => (hlow v _).trans (hW v _).1) (fun v _ => (hW v _).2)

end PortFamily

/-- The ideal contraction is (7):
`Σ_φ (∏_v λ_{φ v}) exp(Σ_ℓ A(φ(ends ℓ).1, φ(ends ℓ).2))`. -/
theorem ideal_eq (P : PhaseData q) {B : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B)
    (ends : E → Λ × Λ) :
    ideal P B ends =
      ∑ φ : Λ → Fin P.n, (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ) := by
  have step : ∀ τ : E × Bool → Fin q × Fin q,
      (∏ v, P.T B (ldeg ends v) (loc ends v τ)) * conn B τ =
        ∑ φ : Λ → Fin P.n, (∏ v, P.lam (φ v)) *
          ((∏ i, Contr.incW P B ends φ i (τ i)) * conn B τ) := by
    intro τ
    unfold PhaseData.T
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Contr.prod_Tterm, mul_assoc]
  unfold ideal
  rw [Finset.sum_congr rfl fun τ _ => step τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← Finset.mul_sum, Contr.sum_prod_conn B (Contr.incW P B ends φ), lscore, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [Contr.exp_A P hq hB]
  exact Contr.edge_sum B (P.c B (φ (ends ℓ).1))⁻¹ (P.c B (φ (ends ℓ).2))⁻¹ (P.x (φ (ends ℓ).1))
    (P.y (φ (ends ℓ).1)) (P.x (φ (ends ℓ).2)) (P.y (φ (ends ℓ).2))

/-- (11) before taking logarithms: the ideal contraction lies between
`λ_min^N e^{S}` and `e^{S}` for the maximal score `S`. -/
theorem ideal_bounds (P : PhaseData q) {B : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B)
    (ends : E → Λ × Λ) {Smax lmin : ℝ} (hmax : ∀ φ, lscore (P.A B) ends φ ≤ Smax)
    (hatt : ∃ φ, lscore (P.A B) ends φ = Smax) (hl0 : 0 ≤ lmin)
    (hl : ∀ s, lmin ≤ P.lam s) :
    lmin ^ Fintype.card Λ * Real.exp Smax ≤ ideal P B ends ∧
      ideal P B ends ≤ Real.exp Smax := by
  rw [ideal_eq P hq hB ends]
  have hlam : ∀ φ : Λ → Fin P.n, 0 ≤ ∏ v, P.lam (φ v) := fun φ =>
    Finset.prod_nonneg fun v _ => (P.lam_pos _).le
  constructor
  · obtain ⟨φ0, hφ0⟩ := hatt
    calc lmin ^ Fintype.card Λ * Real.exp Smax
        ≤ (∏ v, P.lam (φ0 v)) * Real.exp (lscore (P.A B) ends φ0) := by
          rw [hφ0]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => hl0) (fun v _ => hl (φ0 v))
      _ ≤ ∑ φ, (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ) :=
          Finset.single_le_sum
            (f := fun φ => (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ))
            (fun φ _ => mul_nonneg (hlam φ) (Real.exp_pos _).le) (Finset.mem_univ φ0)
  · calc ∑ φ, (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ)
        ≤ ∑ φ : Λ → Fin P.n, (∏ v, P.lam (φ v)) * Real.exp Smax :=
          Finset.sum_le_sum fun φ _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hmax φ)) (hlam φ)
      _ = Real.exp Smax := by
          rw [← Finset.sum_mul, ← Fintype.prod_sum (f := fun (_ : Λ) s => P.lam s), P.lam_sum,
            Finset.prod_const_one, one_mul]

end

end Potts.Hardness
