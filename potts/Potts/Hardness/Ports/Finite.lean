import Mathlib

/-!
# Layer (ii), §1: finiteness of the maximizer set

**Finite-dimensional (algebraic).** PORTS.md §1, paragraph 2; 01 lines 39–44
(the Li–Liu–Wang–Yang interpolation argument).

For `d ≥ 2` and any real matrix `L`, the real solution set of the polynomial system
`x_k^d = Σ_l L_kl x_l` (`k ∈ ι`) is finite, with at most `d^|ι|` points.

Proof. On the solution set every monomial reduces, by replacing a power `x_k^d` with the
linear form `Σ_l L_kl x_l` (which strictly lowers the total degree since `d ≥ 2`), to a
linear combination of the `d^|ι|` reduced monomials whose individual degrees are `< d`.
On a finite set of distinct points every function is a polynomial function (products of
affine functions of separating coordinates interpolate indicators). Hence the number of
points is at most `d^|ι|`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The real solution set of `x_k^d = Σ_l L_kl x_l`. -/
def solSet (d : ℕ) (L : ι → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ k, x k ^ d = ∑ l, L k l * x l}

/-- The monomial function `x ↦ ∏_k x_k^{e_k}` restricted to the points of `s`. -/
def monoF (s : Finset (ι → ℝ)) (e : ι → ℕ) : s → ℝ := fun x => ∏ k, x.1 k ^ e k

theorem monoF_add (s : Finset (ι → ℝ)) (e e' : ι → ℕ) :
    monoF s (e + e') = monoF s e * monoF s e' := by
  funext x; simp [monoF, pow_add, Finset.prod_mul_distrib]

theorem monoF_single (s : Finset (ι → ℝ)) (k : ι) (a : ℕ) (x : s) :
    monoF s (Pi.single k a) x = x.1 k ^ a := by
  unfold monoF
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem monoF_zero (s : Finset (ι → ℝ)) : monoF s 0 = 1 := by
  funext x; simp [monoF]

/-- The span of all monomial functions on `s` is closed under multiplication. -/
theorem monoF_span_mul (s : Finset (ι → ℝ)) {f g : s → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (monoF s)))
    (hg : g ∈ Submodule.span ℝ (Set.range (monoF s))) :
    f * g ∈ Submodule.span ℝ (Set.range (monoF s)) := by
  have := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at this
  refine (Submodule.span_le.2 ?_) this
  rintro _ ⟨a, ⟨e, rfl⟩, b, ⟨e', rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨e + e', monoF_add s e e'⟩

/-- Every function on a finite set of points is a polynomial function. -/
theorem mem_span_monoF (s : Finset (ι → ℝ)) (f : s → ℝ) :
    f ∈ Submodule.span ℝ (Set.range (monoF s)) := by
  set P := Submodule.span ℝ (Set.range (monoF s))
  have hone : (1 : s → ℝ) ∈ P := Submodule.subset_span ⟨0, monoF_zero s⟩
  have hcoord : ∀ k, (fun x : s => x.1 k) ∈ P := fun k =>
    Submodule.subset_span ⟨Pi.single k 1, funext fun x => by rw [monoF_single, pow_one]⟩
  -- indicator functions
  have hind : ∀ x₀ : s, (fun x : s => if x = x₀ then (1 : ℝ) else 0) ∈ P := by
    intro x₀
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : (fun x : s => if x = x₀ then (1 : ℝ) else 0) = 1 := by
        funext x; rw [if_pos (Subtype.ext (Subsingleton.elim _ _))]; rfl
      rw [this]; exact hone
    have hsep : ∀ y : s, y ≠ x₀ → ∃ k, y.1 k ≠ x₀.1 k := fun y hy => by
      by_contra hc
      push Not at hc
      exact hy (Subtype.ext (funext hc))
    choose! kk hkk using hsep
    have hprod : (fun x : s => if x = x₀ then (1 : ℝ) else 0) =
        ∏ y ∈ Finset.univ.erase x₀, fun x : s => (x.1 (kk y) - y.1 (kk y)) /
          (x₀.1 (kk y) - y.1 (kk y)) := by
      funext x
      rw [Finset.prod_apply]
      by_cases hx : x = x₀
      · subst hx
        rw [if_pos rfl]
        refine (Finset.prod_eq_one fun y hy => ?_).symm
        have hy' : y ≠ x := Finset.ne_of_mem_erase hy
        exact div_self (sub_ne_zero.2 (hkk y hy').symm)
      · rw [if_neg hx]
        refine (Finset.prod_eq_zero (i := x) (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩)
          (by simp)).symm
    rw [hprod]
    refine Finset.prod_induction _ (· ∈ P) (fun f g hf hg => monoF_span_mul s hf hg) hone
      fun y _ => ?_
    have : (fun x : s => (x.1 (kk y) - y.1 (kk y)) / (x₀.1 (kk y) - y.1 (kk y))) =
        (x₀.1 (kk y) - y.1 (kk y))⁻¹ • ((fun x : s => x.1 (kk y)) - y.1 (kk y) • 1) := by
      funext x; simp [div_eq_inv_mul]
    rw [this]
    exact P.smul_mem _ (P.sub_mem (hcoord _) (P.smul_mem _ hone))
  have hf : f = ∑ x₀ : s, f x₀ • (fun x : s => if x = x₀ then (1 : ℝ) else 0) := by
    funext x; simp [Finset.sum_apply]
  rw [hf]
  exact P.sum_mem fun x₀ _ => P.smul_mem _ (hind x₀)

/-- At most `d^|ι|` points of the solution set. -/
theorem card_le_of_subset_solSet {d : ℕ} (hd : 2 ≤ d) (L : ι → ι → ℝ) (s : Finset (ι → ℝ))
    (hs : ↑s ⊆ solSet d L) : s.card ≤ d ^ Fintype.card ι := by
  set R : Submodule ℝ (s → ℝ) :=
    Submodule.span ℝ (Set.range fun e : ι → Fin d => monoF s (fun k => (e k : ℕ)))
  -- every monomial reduces into `R`
  have h1 : ∀ N, ∀ e : ι → ℕ, ∑ k, e k = N → monoF s e ∈ R := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro e hN
    by_cases hlt : ∀ k, e k < d
    · exact Submodule.subset_span ⟨fun k => ⟨e k, hlt k⟩, rfl⟩
    push Not at hlt
    obtain ⟨k, hk⟩ := hlt
    set e' : ι → ℕ := e - Pi.single k d
    have he : e = e' + Pi.single k d := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [e']; omega
      · simp [e', Pi.single_apply, hj]
    have hsum : ∑ j, e j = ∑ j, e' j + d := by
      conv_lhs => rw [he]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true]
    have hexp : monoF s e = ∑ l, L k l • monoF s (e' + Pi.single l 1) := by
      funext x
      have hx : x.1 ∈ solSet d L := hs x.2
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, monoF_add, Pi.mul_apply, monoF_single, pow_one]
      rw [he, monoF_add, Pi.mul_apply, monoF_single, hx k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hexp]
    refine R.sum_mem fun l _ => R.smul_mem _ (ih _ ?_ _ rfl)
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    omega
  have hle : Submodule.span ℝ (Set.range (monoF s)) ≤ R :=
    Submodule.span_le.2 (by rintro _ ⟨e, rfl⟩; exact h1 _ e rfl)
  have htop : R = ⊤ := by
    rw [eq_top_iff]
    intro f _
    exact hle (mem_span_monoF s f)
  have hrank : Module.finrank ℝ R ≤ Fintype.card (ι → Fin d) := finrank_range_le_card _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin] at hrank
  exact hrank

/-- **Finiteness**: the real solution set is finite. -/
theorem solSet_finite {d : ℕ} (hd : 2 ≤ d) (L : ι → ι → ℝ) : (solSet d L).Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (d ^ Fintype.card ι + 1)
  have := card_le_of_subset_solSet hd L s hs
  omega

end

end Potts.Hardness.Ports
