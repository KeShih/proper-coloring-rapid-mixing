import Potts.Hardness.Defs
import Potts.Hardness.Ports.Entropy

/-!
# Layer (ii), §1: the Potts table `K = J - (1 - B) I`

**Finite-dimensional.** PORTS.md §1, paragraphs 1–2; 01 lines 37–55.

For `T = K` (`Kt q B a b = K B a b`, i.e. `B` on the diagonal and `1` off it):
* `Kt_row_sum`, `Kt_centered`: the eigenvalues of `K` are `q - r` on the uniform direction
  and `-r` on centered directions (`r = 1 - B`);
* `obj_Kt`: `uᵀ K v = (Σ u)(Σ v) - r Σ u_a v_a`;
* `IsMaxPair.Kt_pos`: maximizing vectors are strictly positive, also at `B = 0`, by
  propagating the support through the maximizer equations (needs `q ≥ 3`);
* `IsMaxPair.Kt_perm`: colour permutations act on maximizing pairs;
* `IsMaxPair.Kt_system`: the maximizer equations, solved for the `d`-th powers with the
  explicit inverse of `K`, become the polynomial system of 01 lines 39–42
  (`U_i^d = c [(Kᵀ)^{-1} V]_i`, `V_i^d = c [K^{-1} U]_i`), used for finiteness;
* the nonuniformity of maximizers is in `Ports/Nonuniform.lean`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-- The Potts interaction as a table on `Fin q × Fin q`. -/
def Kt (q : ℕ) (B : ℝ) : Fin q → Fin q → ℝ := fun a b => K B a b

variable {q : ℕ} {B : ℝ} {d : ℕ}

theorem Kt_nonneg (hB : 0 ≤ B) : ∀ a b : Fin q, 0 ≤ Kt q B a b := fun a b => K_nonneg hB a b

theorem tr_Kt : tr (Kt q B) = Kt q B := by
  funext a b; exact K_comm B b a

theorem Kt_apply (a b : Fin q) : Kt q B a b = 1 - (1 - B) * (if a = b then 1 else 0) := by
  unfold Kt K; split_ifs <;> ring

theorem Kt_perm (π : Equiv.Perm (Fin q)) (a b : Fin q) : Kt q B (π a) (π b) = Kt q B a b := by
  unfold Kt K; simp [π.injective.eq_iff]

/-- Eigenvalue `q - r` on the uniform direction. -/
theorem Kt_row_sum (a : Fin q) : ∑ b, Kt q B a b = q - (1 - B) := by
  simp_rw [Kt_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- Eigenvalue `-r` on centered directions. -/
theorem Kt_centered {z : Fin q → ℝ} (hz : ∑ b, z b = 0) (a : Fin q) :
    ∑ b, Kt q B a b * z b = -(1 - B) * z a := by
  simp_rw [Kt_apply, sub_mul, Finset.sum_sub_distrib, one_mul, hz, mul_assoc, ← Finset.mul_sum]
  simp; ring

theorem obj_Kt (d : ℕ) (α β : Fin q → ℝ) :
    obj (Kt q B) d α β =
      (∑ a, α a ^ d) * (∑ b, β b ^ d) - (1 - B) * ∑ a, α a ^ d * β a ^ d := by
  unfold obj
  have : ∀ a, ∑ b, α a ^ d * Kt q B a b * β b ^ d =
      α a ^ d * ∑ b, β b ^ d - (1 - B) * (α a ^ d * β a ^ d) := by
    intro a
    simp_rw [Kt_apply]
    have e : ∀ b, α a ^ d * (1 - (1 - B) * (if a = b then 1 else 0)) * β b ^ d =
        α a ^ d * β b ^ d - (1 - B) * (if a = b then α a ^ d * β b ^ d else 0) := by
      intro b; split_ifs <;> ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

theorem normT_Kt_pos (hq : 2 ≤ q) (hd : 1 ≤ d) : 0 < normT (Kt q B) d := by
  have h : Kt q B ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    unfold Kt K; simp [Fin.ext_iff]
  exact normT_pos (T := Kt q B) hd (i₀ := ⟨0, by omega⟩) (j₀ := ⟨1, by omega⟩) (by rw [h]; norm_num)

theorem exists_ne_ne (hq : 3 ≤ q) (a b : Fin q) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin q)) ⊆ {a, b} := fun c _ => by
    by_cases hc : c = a
    · simp [hc]
    · simp [h c hc]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

/-- A single off-diagonal term bounds the row sum from below. -/
theorem le_sum_Kt_mul {w : Fin q → ℝ} (hB : 0 ≤ B) (hw : ∀ b, 0 ≤ w b) {a b : Fin q}
    (hab : b ≠ a) : w b ≤ ∑ b', Kt q B a b' * w b' := by
  have hK : Kt q B a b = 1 := by unfold Kt K; simp [Ne.symm hab]
  calc w b = Kt q B a b * w b := by rw [hK, one_mul]
    _ ≤ _ := Finset.single_le_sum (f := fun b' => Kt q B a b' * w b')
        (fun b' _ => mul_nonneg (Kt_nonneg hB a b') (hw b')) (Finset.mem_univ b)

/-- **Positivity of maximizers** (01 line 37), valid also at `B = 0` since `q ≥ 3`. -/
theorem IsMaxPair.Kt_pos {α β : Fin q → ℝ} (hq : 3 ≤ q) (hB : 0 ≤ B) (hd : 1 ≤ d)
    (h : IsMaxPair (Kt q B) d α β) : (∀ a, 0 < α a) ∧ ∀ b, 0 < β b := by
  have hc := normT_Kt_pos (B := B) (by omega : 2 ≤ q) hd
  set c := normT (Kt q B) d
  have hrow := h.row_eq (Kt_nonneg hB) hd hc
  have hcol := h.col_eq (Kt_nonneg hB) hd hc
  have hcol' : ∀ b, ∑ a, Kt q B b a * α a ^ d = c * β b := fun b => by
    rw [← hcol b]; exact Finset.sum_congr rfl fun a _ => by unfold Kt; rw [K_comm]; ring
  -- some coordinate of `β` is positive
  obtain ⟨b₀, hb₀⟩ : ∃ b, 0 < β b := by
    by_contra hne
    push Not at hne
    have : ∑ b, β b ^ (d + 1) = 0 := Finset.sum_eq_zero fun b _ => by
      rw [le_antisymm (hne b) (h.2.1.1 b)]; simp
    rw [h.2.1.2] at this; exact one_ne_zero this
  have hα_off : ∀ a, a ≠ b₀ → 0 < α a := fun a ha => by
    have h1 := le_sum_Kt_mul hB (fun b => pow_nonneg (h.2.1.1 b) d) (Ne.symm ha)
    rw [hrow a] at h1
    have : 0 < c * α a := lt_of_lt_of_le (pow_pos hb₀ d) h1
    exact pos_of_mul_pos_right this hc.le
  have hβ : ∀ b, 0 < β b := fun b => by
    obtain ⟨a₁, ha₁, ha₁'⟩ := exists_ne_ne hq b₀ b
    have h1 := le_sum_Kt_mul hB (fun a => pow_nonneg (h.1.1 a) d) ha₁'
    rw [hcol' b] at h1
    have : 0 < c * β b := lt_of_lt_of_le (pow_pos (hα_off a₁ ha₁) d) h1
    exact pos_of_mul_pos_right this hc.le
  refine ⟨fun a => ?_, hβ⟩
  obtain ⟨b, hb, -⟩ := exists_ne_ne hq a a
  have h1 := le_sum_Kt_mul hB (fun b => pow_nonneg (h.2.1.1 b) d) hb
  rw [hrow a] at h1
  have : 0 < c * α a := lt_of_lt_of_le (pow_pos (hβ b) d) h1
  exact pos_of_mul_pos_right this hc.le

theorem obj_Kt_swap (d : ℕ) (α β : Fin q → ℝ) : obj (Kt q B) d β α = obj (Kt q B) d α β := by
  rw [obj_Kt, obj_Kt, mul_comm (∑ a, β a ^ d)]
  congr 2
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem IsMaxPair.Kt_swap {α β : Fin q → ℝ} (h : IsMaxPair (Kt q B) d α β) :
    IsMaxPair (Kt q B) d β α :=
  ⟨h.2.1, h.1, by rw [obj_Kt_swap]; exact h.2.2⟩

theorem sph_comp_perm {Δ : ℕ} {α : Fin q → ℝ} (hα : α ∈ Sph Δ (Fin q))
    (π : Equiv.Perm (Fin q)) : α ∘ π.symm ∈ Sph Δ (Fin q) :=
  ⟨fun a => hα.1 _, by rw [← hα.2]; exact Equiv.sum_comp π.symm (fun a => α a ^ Δ)⟩

theorem obj_Kt_perm (d : ℕ) (α β : Fin q → ℝ) (π : Equiv.Perm (Fin q)) :
    obj (Kt q B) d (α ∘ π.symm) (β ∘ π.symm) = obj (Kt q B) d α β := by
  rw [obj_Kt, obj_Kt]
  simp only [Function.comp]
  rw [Equiv.sum_comp π.symm (fun a => α a ^ d), Equiv.sum_comp π.symm (fun a => β a ^ d),
    Equiv.sum_comp π.symm (fun a => α a ^ d * β a ^ d)]

/-- **Colour permutations act on maximizing pairs.** -/
theorem IsMaxPair.Kt_perm {α β : Fin q → ℝ} (π : Equiv.Perm (Fin q))
    (h : IsMaxPair (Kt q B) d α β) : IsMaxPair (Kt q B) d (α ∘ π.symm) (β ∘ π.symm) :=
  ⟨sph_comp_perm h.1 π, sph_comp_perm h.2.1 π, by rw [obj_Kt_perm]; exact h.2.2⟩

/-- **The polynomial system** of 01 lines 39–42: with `r = 1 - B`,
`α_a^d = (c/r) (Σ β / (q - r) - β_a)` and `β_b^d = (c/r) (Σ α / (q - r) - α_b)`. -/
theorem IsMaxPair.Kt_system {α β : Fin q → ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B) (hB1 : B < 1)
    (hd : 1 ≤ d) (h : IsMaxPair (Kt q B) d α β) :
    (∀ a, α a ^ d = normT (Kt q B) d / (1 - B) * ((∑ b, β b) / (q - (1 - B)) - β a)) ∧
      ∀ b, β b ^ d = normT (Kt q B) d / (1 - B) * ((∑ a, α a) / (q - (1 - B)) - α b) := by
  have hc := normT_Kt_pos (B := B) hq hd
  have hK := Kt_nonneg (q := q) hB
  have hr : 0 < 1 - B := by linarith
  have hqr : 0 < (q : ℝ) - (1 - B) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hrowK : ∀ (w : Fin q → ℝ) a, ∑ b, Kt q B a b * w b = ∑ b, w b - (1 - B) * w a := by
    intro w a
    simp_rw [Kt_apply, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    simp
  have Erow : ∀ a, ∑ b, β b ^ d - (1 - B) * β a ^ d = normT (Kt q B) d * α a := fun a => by
    rw [← hrowK (fun b => β b ^ d) a]; exact h.row_eq hK hd hc a
  have Ecol : ∀ b, ∑ a, α a ^ d - (1 - B) * α b ^ d = normT (Kt q B) d * β b := fun b => by
    rw [← hrowK (fun a => α a ^ d) b, ← h.col_eq hK hd hc b]
    exact Finset.sum_congr rfl fun a _ => by unfold Kt; rw [K_comm]; ring
  -- summing the equations
  have hsum : ∀ (f g : Fin q → ℝ), (∀ b, ∑ a, f a - (1 - B) * f b = normT (Kt q B) d * g b) →
      ∑ a, f a = normT (Kt q B) d * (∑ b, g b) / (q - (1 - B)) := by
    intro f g hfg
    have := Finset.sum_congr rfl (fun b (_ : b ∈ (Finset.univ : Finset (Fin q))) => hfg b)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [eq_div_iff hqr.ne']
    linarith
  have Sα := hsum (fun a => α a ^ d) β Ecol
  have Sβ := hsum (fun b => β b ^ d) α Erow
  constructor
  · intro a
    have e := Ecol a
    apply mul_left_cancel₀ hr.ne'
    rw [show (1 - B) * α a ^ d = ∑ a, α a ^ d - normT (Kt q B) d * β a by linarith, Sα]
    field_simp
  · intro b
    have e := Erow b
    apply mul_left_cancel₀ hr.ne'
    rw [show (1 - B) * β b ^ d = ∑ b, β b ^ d - normT (Kt q B) d * α b by linarith, Sβ]
    field_simp

end

end Potts.Hardness.Ports
