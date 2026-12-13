import Potts.Hardness.Ports.Tensor
import Potts.Hardness.Ports.Finite
import Potts.Hardness.Ports.Nonuniform

/-!
# Layer (ii), §1: the finite phase set

**Finite-dimensional.** PORTS.md §1; 01 lines 37–55 and (2).

`ParamRange q d B` is the parameter range of PORTS.md, "The precise conclusion", with
`Δ = d + 1`: `q ≥ 3`, `Δ ≥ 3`, `0 ≤ B < 1`, `q < (1 - B) Δ`.

The phases are the maximizing pairs `(α_s, β_s)` of `K` (`phaseSet`); they form a finite
set (`phaseSet_finite`, from `solSet_finite` applied to `IsMaxPair.Kt_system`). The cavity
vectors `x_s = α_s^d / Σ α_s^d`, `y_s = β_s^d / Σ β_s^d` (`= u_s / ‖u_s‖_1`, 01 line 51)
are strictly positive probability vectors, `x_s` determines `s`, no `x_s` is uniform, and
colour permutations act. `FinitePhases q` packages exactly these properties (the fields
of `PhaseData` other than the phase law), and `phases` constructs it. The dominant edge
types are `Q_s(a,b) = x_s(a) K_ab y_s(b) / c_s` with `c_s = x_sᵀ K y_s` (`phases_table`).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-- The parameter range (with `Δ = d + 1`). -/
structure ParamRange (q d : ℕ) (B : ℝ) : Prop where
  hq : 3 ≤ q
  hd : 2 ≤ d
  hB0 : 0 ≤ B
  hB1 : B < 1
  hqΔ : (q : ℝ) < (1 - B) * (d + 1)

/-- Finite phase data without the phase law: the full set of maximizing phases. -/
structure FinitePhases (q : ℕ) where
  N : ℕ
  x : Fin N → Fin q → ℝ
  y : Fin N → Fin q → ℝ
  x_pos : ∀ s a, 0 < x s a
  y_pos : ∀ s a, 0 < y s a
  x_sum : ∀ s, ∑ a, x s a = 1
  y_sum : ∀ s, ∑ a, y s a = 1
  x_injective : Function.Injective x
  x_nonuniform : ∀ s, ∃ a b, x s a ≠ x s b
  act : Equiv.Perm (Fin q) → Fin N → Fin N
  x_act : ∀ π s a, x (act π s) (π a) = x s a
  y_act : ∀ π s a, y (act π s) (π a) = y s a

/-- The cavity normaliser `c_s = x_sᵀ K y_s`. -/
def FinitePhases.c {q : ℕ} (F : FinitePhases q) (B : ℝ) (s : Fin F.N) : ℝ :=
  kform B (F.x s) (F.y s)

/-- The dominant edge type `Q_s(a,b) = x_s(a) K_ab y_s(b) / c_s` (01 (2)). -/
def FinitePhases.Qtab {q : ℕ} (F : FinitePhases q) (B : ℝ) (s : Fin F.N) :
    Fin q → Fin q → ℝ :=
  fun a b => F.x s a * K B a b * F.y s b / F.c B s

/-- The set of maximizing pairs of `K` (the phases). -/
def phaseSet (q d : ℕ) (B : ℝ) : Set ((Fin q → ℝ) × (Fin q → ℝ)) :=
  {z | IsMaxPair (Kt q B) d z.1 z.2}

/-- The normalized cavity vector `α^d / Σ α^d`. -/
def cavity {q : ℕ} (d : ℕ) (α : Fin q → ℝ) : Fin q → ℝ := fun a => α a ^ d / ∑ b, α b ^ d

variable {q d : ℕ} {B : ℝ}

theorem ParamRange.hd1 (h : ParamRange q d B) : 1 ≤ d := by have := h.hd; omega

theorem ParamRange.hq2 (h : ParamRange q d B) : 2 ≤ q := by have := h.hq; omega

/-! ### Cavity vectors -/

theorem cavity_pos {α : Fin q → ℝ} (hα : ∀ a, 0 < α a) (a : Fin q) : 0 < cavity d α a := by
  unfold cavity
  have : 0 < ∑ b, α b ^ d := Finset.sum_pos (fun b _ => pow_pos (hα b) d)
    ⟨a, Finset.mem_univ a⟩
  exact div_pos (pow_pos (hα a) d) this

theorem cavity_sum {α : Fin q → ℝ} (hα : ∀ a, 0 < α a) (hq : 1 ≤ q) :
    ∑ a, cavity d α a = 1 := by
  unfold cavity
  have : 0 < ∑ b, α b ^ d := Finset.sum_pos (fun b _ => pow_pos (hα b) d)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [← Finset.sum_div, div_self this.ne']

theorem cavity_perm (α : Fin q → ℝ) (π : Equiv.Perm (Fin q)) (a : Fin q) :
    cavity d (α ∘ π.symm) (π a) = cavity d α a := by
  unfold cavity
  simp only [Function.comp, Equiv.symm_apply_apply]
  rw [Equiv.sum_comp π.symm (fun b => α b ^ d)]

theorem cavity_nonuniform {α : Fin q → ℝ} (hα : ∀ a, 0 ≤ α a) (hd : 1 ≤ d)
    (h : ∃ a b, α a ≠ α b) : ∃ a b, cavity d α a ≠ cavity d α b := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, fun heq => hab ?_⟩
  unfold cavity at heq
  by_cases hS : ∑ c, α c ^ d = 0
  · have h0 : ∀ c, α c = 0 := fun c => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => pow_nonneg (hα c) d).1 hS c
        (Finset.mem_univ c)
      exact (pow_eq_zero_iff (by omega)).1 this
    rw [h0 a, h0 b]
  · rw [div_left_inj' hS] at heq
    exact (pow_left_inj₀ (hα a) (hα b) (by omega)).1 heq

/-! ### The phase set -/

theorem mem_phaseSet {z : (Fin q → ℝ) × (Fin q → ℝ)} :
    z ∈ phaseSet q d B ↔ IsMaxPair (Kt q B) d z.1 z.2 := Iff.rfl

/-- **Finiteness of the phase set** (01 lines 39–44): the pairs `(α, β)` solve the
polynomial system `IsMaxPair.Kt_system`, which has finitely many real solutions. -/
theorem phaseSet_finite (h : ParamRange q d B) : (phaseSet q d B).Finite := by
  set c := normT (Kt q B) d
  set r := 1 - B
  set M : Fin q → Fin q → ℝ := fun a b => c / r * (1 / ((q : ℝ) - r) - if a = b then 1 else 0)
  set L : Fin q ⊕ Fin q → Fin q ⊕ Fin q → ℝ := fun k l =>
    Sum.elim (fun a => Sum.elim (fun _ => 0) (fun b => M a b) l)
      (fun b => Sum.elim (fun a => M a b) (fun _ => 0) l) k
  have hM : ∀ (w : Fin q → ℝ) a, ∑ b, M a b * w b = c / r * ((∑ b, w b) / ((q : ℝ) - r) - w a) := by
    intro w a
    have e : ∀ b, M a b * w b = c / r / ((q : ℝ) - r) * w b - c / r * (if a = b then w b else 0) := by
      intro b; simp only [M]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
    ring
  have hM' : ∀ (w : Fin q → ℝ) b, ∑ a, M a b * w a = c / r * ((∑ a, w a) / ((q : ℝ) - r) - w b) := by
    intro w b
    rw [← hM w b]
    exact Finset.sum_congr rfl fun a _ => by simp only [M, eq_comm (a := a)]
  have hsub : (fun z : (Fin q → ℝ) × (Fin q → ℝ) => Sum.elim z.1 z.2) '' phaseSet q d B ⊆
      solSet d L := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_phaseSet.1 hz).Kt_system h.hq2 h.hB0 h.hB1 h.hd1
    intro k
    rw [Fintype.sum_sum_type]
    rcases k with a | b
    · simp only [L, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
      rw [hM, h1 a]
    · simp only [L, Sum.elim_inr, Sum.elim_inl, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hM', h2 b]
  have hinj : Set.InjOn (fun z : (Fin q → ℝ) × (Fin q → ℝ) => Sum.elim z.1 z.2)
      (phaseSet q d B) := by
    intro z _ z' _ hzz
    have h1 : z.1 = z'.1 := funext fun a => by simpa using congr_fun hzz (Sum.inl a)
    have h2 : z.2 = z'.2 := funext fun b => by simpa using congr_fun hzz (Sum.inr b)
    exact Prod.ext h1 h2
  exact ((solSet_finite h.hd L).subset hsub).of_finite_image hinj

theorem phaseSet_nonempty (h : ParamRange q d B) : (phaseSet q d B).Nonempty := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  obtain ⟨α, β, hαβ⟩ := exists_isMaxPair (Kt q B) d
  exact ⟨(α, β), hαβ⟩

/-- Equal cavity vectors give equal phases (01 line 55). -/
theorem phase_eq_of_cavity_eq (h : ParamRange q d B) {z z' : (Fin q → ℝ) × (Fin q → ℝ)}
    (hz : z ∈ phaseSet q d B) (hz' : z' ∈ phaseSet q d B)
    (hx : cavity d z.1 = cavity d z'.1) : z = z' := by
  obtain ⟨α, β⟩ := z
  obtain ⟨α', β'⟩ := z'
  have hm := mem_phaseSet.1 hz
  have hm' := mem_phaseSet.1 hz'
  simp only at hm hm' hx
  have hpos := (hm.Kt_pos h.hq h.hB0 h.hd1).1
  have hpos' := (hm'.Kt_pos h.hq h.hB0 h.hd1).1
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by have := h.hq; omega⟩,
    Finset.mem_univ _⟩
  set S := ∑ b, α b ^ d with hS_def
  set S' := ∑ b, α' b ^ d with hS'_def
  have hS : 0 < S := Finset.sum_pos (fun b _ => pow_pos (hpos b) d) hne
  have hS' : 0 < S' := Finset.sum_pos (fun b _ => pow_pos (hpos' b) d) hne
  have hd0 : d ≠ 0 := by have := h.hd; omega
  have key : ∀ a, α a ^ d * S' = α' a ^ d * S := fun a => by
    have := congr_fun hx a
    unfold cavity at this
    rw [← hS_def, ← hS'_def, div_eq_div_iff hS.ne' hS'.ne'] at this
    linarith
  have hlt : ∀ (u v : Fin q → ℝ) (U V : ℝ), (∀ a, 0 < u a) → (∀ a, 0 < v a) → 0 < U → 0 < V →
      U < V → (∀ a, u a ^ d * V = v a ^ d * U) → ∑ a, u a ^ (d + 1) < ∑ a, v a ^ (d + 1) := by
    intro u v U V hu hv hU hV hUV hk
    refine Finset.sum_lt_sum_of_nonempty hne fun a _ => ?_
    have h1 : u a ^ d < v a ^ d := by
      have := hk a
      by_contra hc; push Not at hc
      have h2 : v a ^ d * U < v a ^ d * V := mul_lt_mul_of_pos_left hUV (pow_pos (hv a) d)
      nlinarith [mul_le_mul_of_nonneg_right hc hV.le]
    have h3 : u a < v a := (pow_lt_pow_iff_left₀ (hu a).le (hv a).le hd0).1 h1
    exact pow_lt_pow_left₀ h3 (hu a).le (Nat.succ_ne_zero d)
  have hSS : S = S' := by
    rcases lt_trichotomy S S' with h1 | h1 | h1
    · exfalso
      have := hlt α α' S S' hpos hpos' hS hS' h1 key
      rw [hm.1.2, hm'.1.2] at this; exact lt_irrefl _ this
    · exact h1
    · exfalso
      have := hlt α' α S' S hpos' hpos hS' hS h1 (fun a => (key a).symm)
      rw [hm.1.2, hm'.1.2] at this; exact lt_irrefl _ this
  have hα : α = α' := funext fun a => by
    have h1 := key a
    rw [hSS] at h1
    have h2 : α a ^ d = α' a ^ d := mul_right_cancel₀ hS'.ne' h1
    exact (pow_left_inj₀ (hpos a).le (hpos' a).le hd0).1 h2
  subst hα
  have hc := normT_Kt_pos (B := B) h.hq2 h.hd1
  rw [hm.right_unique (Kt_nonneg h.hB0) h.hd1 hc hm']

/-! ### The finite phase data -/

/-- The phase set as a finite type. -/
def phaseFintype (h : ParamRange q d B) : Fintype (phaseSet q d B) := (phaseSet_finite h).fintype

/-- An enumeration of the phases. -/
def phaseEquiv (h : ParamRange q d B) :
    Fin (@Fintype.card _ (phaseFintype h)) ≃ phaseSet q d B :=
  (@Fintype.equivFin _ (phaseFintype h)).symm

theorem phaseEquiv_pos (h : ParamRange q d B) (s : Fin (@Fintype.card _ (phaseFintype h))) :
    (∀ a, 0 < ((phaseEquiv h s).1.1) a) ∧ ∀ a, 0 < ((phaseEquiv h s).1.2) a :=
  (mem_phaseSet.1 (phaseEquiv h s).2).Kt_pos h.hq h.hB0 h.hd1

/-- The colour action on phases. -/
def phaseAct (h : ParamRange q d B) (π : Equiv.Perm (Fin q))
    (s : Fin (@Fintype.card _ (phaseFintype h))) : Fin (@Fintype.card _ (phaseFintype h)) :=
  (phaseEquiv h).symm ⟨((phaseEquiv h s).1.1 ∘ π.symm, (phaseEquiv h s).1.2 ∘ π.symm),
    (mem_phaseSet.1 (phaseEquiv h s).2).Kt_perm π⟩

/-- The finite phase data of the maximizing phases of `K`. -/
def phases (h : ParamRange q d B) : FinitePhases q where
  N := @Fintype.card _ (phaseFintype h)
  x s := cavity d (phaseEquiv h s).1.1
  y s := cavity d (phaseEquiv h s).1.2
  x_pos s := cavity_pos (phaseEquiv_pos h s).1
  y_pos s := cavity_pos (phaseEquiv_pos h s).2
  x_sum s := cavity_sum (phaseEquiv_pos h s).1 (by have := h.hq; omega)
  y_sum s := cavity_sum (phaseEquiv_pos h s).2 (by have := h.hq; omega)
  x_injective s s' hss := (phaseEquiv h).injective (Subtype.ext
    (phase_eq_of_cavity_eq h (phaseEquiv h s).2 (phaseEquiv h s').2 hss))
  x_nonuniform s := cavity_nonuniform (fun a => ((phaseEquiv h s).2).1.1 a) h.hd1
    ((mem_phaseSet.1 (phaseEquiv h s).2).Kt_nonuniform h.hq2 h.hB0 h.hd1 h.hqΔ)
  act := phaseAct h
  x_act π s a := by
    simp only [phaseAct, Equiv.apply_symm_apply]
    exact cavity_perm _ π a
  y_act π s a := by
    simp only [phaseAct, Equiv.apply_symm_apply]
    exact cavity_perm _ π a

/-- The phases of `phases h` are maximizing pairs, with the cavity vectors as `x, y`. -/
theorem phases_spec (h : ParamRange q d B) (s : Fin (phases h).N) :
    ∃ α β, IsMaxPair (Kt q B) d α β ∧ (phases h).x s = cavity d α ∧
      (phases h).y s = cavity d β :=
  ⟨_, _, mem_phaseSet.1 (phaseEquiv h s).2, rfl, rfl⟩

/-- Every maximizing pair is a phase of `phases h`. -/
theorem phases_complete (h : ParamRange q d B) {α β : Fin q → ℝ}
    (hαβ : IsMaxPair (Kt q B) d α β) :
    ∃ s, (phases h).x s = cavity d α ∧ (phases h).y s = cavity d β := by
  refine ⟨(phaseEquiv h).symm ⟨(α, β), hαβ⟩, ?_, ?_⟩ <;>
    simp only [phases, Equiv.apply_symm_apply]

/-- The dominant edge types are the product-scaled tables:
`Q_s = diag(α^d) K diag(β^d) / c` (01 (2)). -/
theorem phases_table (h : ParamRange q d B) {α β : Fin q → ℝ}
    (hαβ : IsMaxPair (Kt q B) d α β) (s : Fin (phases h).N)
    (hx : (phases h).x s = cavity d α) (hy : (phases h).y s = cavity d β) :
    (phases h).Qtab B s = table (Kt q B) d (normT (Kt q B) d) α β := by
  obtain ⟨hα, hβ⟩ := hαβ.Kt_pos h.hq h.hB0 h.hd1
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by have := h.hq; omega⟩,
    Finset.mem_univ _⟩
  have hSα : 0 < ∑ b, α b ^ d := Finset.sum_pos (fun b _ => pow_pos (hα b) d) hne
  have hSβ : 0 < ∑ b, β b ^ d := Finset.sum_pos (fun b _ => pow_pos (hβ b) d) hne
  have hc := normT_Kt_pos (B := B) h.hq2 h.hd1
  have hk : kform B (cavity d α) (cavity d β) =
      normT (Kt q B) d / ((∑ b, α b ^ d) * ∑ b, β b ^ d) := by
    rw [← hαβ.2.2]
    unfold kform cavity obj Kt
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  funext a b
  unfold FinitePhases.Qtab FinitePhases.c table
  rw [hx, hy, hk]
  unfold cavity Kt
  field_simp

end

end Potts.Hardness.Ports
