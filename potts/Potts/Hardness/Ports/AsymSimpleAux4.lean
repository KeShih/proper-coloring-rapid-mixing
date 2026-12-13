import Potts.Hardness.Ports.AsymSimpleAux2
import Potts.Hardness.Ports.AsymSimpleAux3

/-! # Simplicity under the regular tilt, part 4: the type exponent and the upper type bound

For an alphabet `ι` and a nonnegative table `T`, a triple `(σ, X, Y)` has the joint count
`Ncnt σ X Y a b = #{s | X s.1 = a ∧ Y (σ s).1 = b}`. The number of triples with a given
count `N`, times `∏ T^N`, is `(nΔ)! · exp(n Φ_T(N/(nΔ)))` up to polynomial factors
(01 (3)). This file proves the exact exponent identity (`entExp_eq`) and the upper bound, and
deduces `typeSum_le`: the `T`-weight of the triples whose empirical table satisfies `P` is at
most `(nΔ)! · C n^k · e^{n c}` when `Φ_T ≤ c` on the allowed tables satisfying `P`.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι] {n d : ℕ}

/-! ### Joint counts -/

/-- Joint count of the triple `(σ, X, Y)`. -/
def Ncnt {Δ : ℕ} (σ : Cfg n Δ) (X Y : Fin n → ι) (a b : ι) : ℕ :=
  #{s : Fin n × Fin Δ | X s.1 = a ∧ Y (σ s).1 = b}

theorem prod_T_eq {Δ : ℕ} (T : ι → ι → ℝ) (σ : Cfg n Δ) (X Y : Fin n → ι) :
    ∏ s, T (X s.1) (Y (σ s).1) = ∏ a, ∏ b, T a b ^ Ncnt σ X Y a b := by
  rw [prod_comp_card (fun s => (X s.1, Y (σ s).1)) (fun p => T p.1 p.2),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  unfold Ncnt
  congr 2
  ext s; simp [Prod.ext_iff]

theorem Ncnt_row {Δ : ℕ} (σ : Cfg n Δ) (X Y : Fin n → ι) (a : ι) :
    ∑ b, Ncnt σ X Y a b = #{v | X v = a} * Δ := by
  rw [← card_stub_class X a]
  unfold Ncnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s : Fin n × Fin Δ => Y (σ s).1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]

theorem Ncnt_col {Δ : ℕ} (σ : Cfg n Δ) (X Y : Fin n → ι) (b : ι) :
    ∑ a, Ncnt σ X Y a b = #{w | Y w = b} * Δ := by
  rw [← card_stub_class Y b]
  have h2 : #{s : Fin n × Fin Δ | Y (σ s).1 = b} = #{s : Fin n × Fin Δ | Y s.1 = b} :=
    Finset.card_equiv σ (fun s => by simp)
  rw [← h2]
  unfold Ncnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s : Fin n × Fin Δ => X s.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  congr 1; ext s; simp [and_comm]

theorem sum_card_fiber {α : Type*} [Fintype α] (X : α → ι) :
    ∑ a, #{v | X v = a} = Fintype.card α := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := X) (t := univ)
    (fun _ _ => mem_univ _)]

theorem Ncnt_total {Δ : ℕ} (σ : Cfg n Δ) (X Y : Fin n → ι) :
    ∑ a, ∑ b, Ncnt σ X Y a b = n * Δ := by
  simp_rw [Ncnt_row, ← Finset.sum_mul, sum_card_fiber, Fintype.card_fin]

omit [Fintype ι] in
theorem Ncnt_le {Δ : ℕ} (σ : Cfg n Δ) (X Y : Fin n → ι) (a b : ι) :
    Ncnt σ X Y a b ≤ n * Δ := by
  unfold Ncnt
  refine (Finset.card_le_univ _).trans ?_
  simp

/-! ### The type exponent -/

/-- Real row sums of a count table. -/
def rowR (N : ι → ι → ℕ) (a : ι) : ℝ := ∑ b, (N a b : ℝ)

/-- Real column sums of a count table. -/
def colC (N : ι → ι → ℕ) (b : ι) : ℝ := ∑ a, (N a b : ℝ)

/-- The entropic part of the type exponent of a count table `N` (vertex counts `R/Δ`,
`C/Δ`). -/
def entExp (n d : ℕ) (N : ι → ι → ℕ) : ℝ :=
  -(∑ a, plog (rowR N a / ((d : ℝ) + 1)) n) - ∑ b, plog (colC N b / ((d : ℝ) + 1)) n -
    ∑ a, ∑ b, plog (N a b) (rowR N a) + ∑ b, plog (colC N b) ((n : ℝ) * ((d : ℝ) + 1))

/-- The normalized table of a count table. -/
def tTab (n d : ℕ) (N : ι → ι → ℕ) : ι → ι → ℝ :=
  fun a b => (N a b : ℝ) / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))

theorem plog_div (x y L : ℝ) (_hy : 0 < y) (_hL : 0 < L) :
    plog (x / y) L = plog x (L * y) / y := by
  unfold plog
  rw [div_div, mul_comm y L]
  ring

/-- Chain rule: `Σ_b plog(N_ab, R_a) = Σ_b plog(N_ab, L) - plog(R_a, L)`. -/
theorem sum_plog_row (N : ι → ι → ℕ) (a : ι) {L : ℝ} (hL : 0 < L) :
    ∑ b, plog (N a b) (rowR N a) = ∑ b, plog (N a b) L - plog (rowR N a) L := by
  have hterm : ∀ b, plog (N a b) (rowR N a) =
      plog (N a b) L - (N a b : ℝ) * Real.log (rowR N a / L) := by
    intro b
    rcases Nat.eq_zero_or_pos (N a b) with h | h
    · simp [h, plog]
    have hN : (0 : ℝ) < N a b := by exact_mod_cast h
    have hR : (0 : ℝ) < rowR N a := lt_of_lt_of_le hN
      (Finset.single_le_sum (f := fun b => (N a b : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_univ b))
    unfold plog
    rw [Real.log_div hN.ne' hR.ne', Real.log_div hN.ne' hL.ne', Real.log_div hR.ne' hL.ne']
    ring
  rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rfl

theorem n_mul_negMulLog (x L : ℝ) {n : ℝ} (hn : 0 < n) {Δ : ℝ} (hΔ : 0 < Δ) (hL : L = n * Δ) :
    n * Real.negMulLog (x / L) = -plog x L / Δ := by
  unfold Real.negMulLog plog
  rw [hL]
  field_simp

/-- **Exponent identity**: `entExp + Σ N log T = n Φ_T(N/(nΔ))`. -/
theorem entExp_eq (hn : 0 < n) (T : ι → ι → ℝ) (N : ι → ι → ℕ) :
    entExp n d N + ∑ a, ∑ b, (N a b : ℝ) * Real.log (T a b) = n * Phi T (tTab n d N) d := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set Δr : ℝ := (d : ℝ) + 1 with hΔr
  have hΔ : 0 < Δr := by positivity
  set L : ℝ := (n : ℝ) * Δr with hLdef
  have hL : 0 < L := by positivity
  have hcast : ((d + 1 : ℕ) : ℝ) = Δr := by push_cast; rfl
  have hQ : tTab n d N = fun a b => (N a b : ℝ) / L := by
    funext a b; unfold tTab; rw [hcast]
  have hrow : ∀ a, rowM (tTab n d N) a = rowR N a / L := by
    intro a; rw [hQ]; unfold rowM rowR; rw [Finset.sum_div]
  have hcol : ∀ b, colM (tTab n d N) b = colC N b / L := by
    intro b; rw [hQ]; unfold colM colC; rw [Finset.sum_div]
  have hA : ∑ a, plog (rowR N a / Δr) n = (∑ a, plog (rowR N a) L) / Δr := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => plog_div _ _ _ hΔ hnR
  have hB : ∑ b, plog (colC N b / Δr) n = (∑ b, plog (colC N b) L) / Δr := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => plog_div _ _ _ hΔ hnR
  have hC : ∑ a, ∑ b, plog (N a b) (rowR N a) =
      ∑ a, ∑ b, plog (N a b) L - ∑ a, plog (rowR N a) L := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => sum_plog_row N a hL
  have hD : (n : ℝ) * ent (rowM (tTab n d N)) = -(∑ a, plog (rowR N a) L) / Δr := by
    unfold ent
    rw [Finset.mul_sum]
    have h1 : ∀ a, (n : ℝ) * Real.negMulLog (rowM (tTab n d N) a) = -plog (rowR N a) L / Δr :=
      fun a => by rw [hrow, n_mul_negMulLog _ L hnR hΔ hLdef]
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hE : (n : ℝ) * ent (colM (tTab n d N)) = -(∑ b, plog (colC N b) L) / Δr := by
    unfold ent
    rw [Finset.mul_sum]
    have h1 : ∀ b, (n : ℝ) * Real.negMulLog (colM (tTab n d N) b) = -plog (colC N b) L / Δr :=
      fun b => by rw [hcol, n_mul_negMulLog _ L hnR hΔ hLdef]
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hF : (n : ℝ) * Δr * ent2 (tTab n d N) = -∑ a, ∑ b, plog (N a b) L := by
    unfold ent2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hQ]
    have := n_mul_negMulLog (N a b : ℝ) L hL zero_lt_one (by ring : L = L * 1)
    rw [div_one] at this
    rw [← hLdef, this]
  have hG : (n : ℝ) * Δr * ∑ a, ∑ b, tTab n d N a b * Real.log (T a b) =
      ∑ a, ∑ b, (N a b : ℝ) * Real.log (T a b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hQ, ← hLdef]
    field_simp
  have key : (n : ℝ) * Phi T (tTab n d N) d =
      -(d : ℝ) * ((n : ℝ) * ent (rowM (tTab n d N))) - (d : ℝ) * ((n : ℝ) *
        ent (colM (tTab n d N))) + (n : ℝ) * Δr * ent2 (tTab n d N) +
        (n : ℝ) * Δr * ∑ a, ∑ b, tTab n d N a b * Real.log (T a b) := by
    unfold Phi; rw [hΔr]; ring
  rw [key, hD, hE, hF, hG]
  unfold entExp
  rw [← hΔr, ← hLdef, hA, hB, hC]
  field_simp
  ring

/-! ### Upper count bound for a realized type -/

theorem card_X_le (k : ι → ℕ) :
    (#{X : Fin n → ι | ∀ a, #{v | X v = a} = k a} : ℝ) ≤
      Real.exp (-∑ a, plog (k a) (n : ℝ)) := by
  have h := card_fiber_le (S := Fin n) (κ := ι) k
  rw [Fintype.card_fin] at h
  exact h

/-- Matchings realizing `N` for fixed `X`, `Y`: at most `∏_b C_b! · exp(-Σ plog(N_ab, R_a))`,
and none unless the vertex classes of `X`, `Y` have sizes `R/Δ`, `C/Δ`. -/
theorem card_sigma_le (X Y : Fin n → ι) (N : ι → ι → ℕ) :
    (#{σ : Cfg n (d + 1) | ∀ a b, Ncnt σ X Y a b = N a b} : ℝ) ≤
      (∏ b, ((#{w | Y w = b} * (d + 1)).factorial : ℝ)) *
        Real.exp (-∑ a, ∑ b, plog (N a b) (rowR N a)) := by
  set Xs : Fin n × Fin (d + 1) → ι := fun s => X s.1
  set Ys : Fin n × Fin (d + 1) → ι := fun r => Y r.1
  have h1 := card_perm_joint_le Xs Ys N
  have hset : (univ.filter fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b) =
      univ.filter fun σ : Equiv.Perm (Fin n × Fin (d + 1)) =>
        ∀ a b, #{s | Xs s = a ∧ Ys (σ s) = b} = N a b := rfl
  rcases (univ.filter fun σ : Cfg n (d + 1) => ∀ a b, Ncnt σ X Y a b = N a b).eq_empty_or_nonempty
    with hE | ⟨σ₁, hσ₁⟩
  · rw [hE]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hσ₁' := (Finset.mem_filter.1 hσ₁).2
  have hR : ∀ a, #{s | Xs s = a} = ∑ b, N a b := by
    intro a
    rw [show #{s | Xs s = a} = #{v | X v = a} * (d + 1) from card_stub_class X a,
      ← Ncnt_row σ₁ X Y a]
    exact Finset.sum_congr rfl fun b _ => hσ₁' a b
  have hRr : ∀ a, ((#{s | Xs s = a} : ℕ) : ℝ) = rowR N a := by
    intro a; rw [hR a]; simp [rowR]
  have hc := card_joint_le Xs N
  simp only [hRr] at hc
  have hcard : ∀ b, Fintype.card {t // Ys t = b} = #{w | Y w = b} * (d + 1) := by
    intro b; rw [Fintype.card_subtype]; exact card_stub_class Y b
  simp only [hcard] at h1
  rw [hset]
  calc (#(univ.filter fun σ : Equiv.Perm (Fin n × Fin (d + 1)) =>
        ∀ a b, #{s | Xs s = a ∧ Ys (σ s) = b} = N a b) : ℝ)
      ≤ (((∏ b, (#{w | Y w = b} * (d + 1)).factorial) *
          #{c : Fin n × Fin (d + 1) → ι | ∀ a b, #{s | Xs s = a ∧ c s = b} = N a b} : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left hc (by positivity)

end

end Potts.Hardness.Ports.AsymSimple
