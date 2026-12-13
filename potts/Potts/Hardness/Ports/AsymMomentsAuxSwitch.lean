import Potts.Hardness.Ports.AsymMomentsAuxCount

/-!
# Switching: simple configurations carry a fixed fraction of any class-invariant weight

PORTS §2 (paragraph 2) and §5 (paragraph 2), 01 line 83. Fix right-vertex classes
`Y : Fin n → χ`, every class of size at least `ξ n`, and a nonnegative weight `w` on
configurations invariant under swapping two right stubs of the same class (for the
first moment, `w σ = cfgWeight B σ x y`, see `MomentsAudit.cfgWeight_swap`). Then
`Σ_{simple} w ≥ c Σ w` with `c > 0` depending only on `Δ, ξ` (`simple_fraction_ge`).

* `parallel_pair_weight` (first switching estimate): two given distinct stubs land in one
  right vertex with weighted probability at most `(Δ - 1)/(Δ (D₀ - 1))`; hence the
  weighted mean number of ordered parallel pairs is at most `2 Δ² / ξ` (Markov).
* `switch_step`: for `j ≥ 1`, `(Δ D₀ - 2Δ²) U_j ≤ n Δ³ Σ_{k<j} U_k`, where `U_j` is the
  mass of configurations with exactly `j` ordered parallel pairs. The switch moves one
  duplicated stub `s₁` (at left vertex `x`, matched into `y`) to a right stub `b` of the
  same class with `b.1 ∉ N(x)`, `(σ⁻¹ b).1 ∉ N(y)` (`switch_lt`: the set of parallel
  pairs strictly shrinks); the preimages of a switched configuration are determined by
  `s₁` and its old partner, a stub at a neighbour of `s₁.1` (at most `n Δ · Δ²`).
* `simple_fraction_ge`: iteration `L_{j+1} ≤ (1 + C) L_j` up to a fixed `J`, with
  `C = 2 Δ²/ξ`, and Markov for the mass beyond `J`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymMoments

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

set_option linter.unusedSectionVars false

variable {n Δ : ℕ} {χ : Type*} [DecidableEq χ]

/-! ### Weighted double counting -/

theorem card_mul_eq_sum_ite {γ : Type*} [Fintype γ] (P : γ → Prop) (c : ℝ) :
    (#{g | P g} : ℝ) * c = ∑ g, if P g then c else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  simp

theorem double_count {α β : Type*} [Fintype α] [Fintype β]
    (wα : α → ℝ) (wβ : β → ℝ) (hα : ∀ a, 0 ≤ wα a) (hβ : ∀ b, 0 ≤ wβ b)
    (R : α → β → Prop) (a₀ b₀ : ℕ)
    (hsrc : ∀ a, 0 < wα a → a₀ ≤ #{b | R a b}) (htgt : ∀ b, #{a | R a b} ≤ b₀)
    (hwt : ∀ a b, R a b → wα a ≤ wβ b) :
    (a₀ : ℝ) * ∑ a, wα a ≤ b₀ * ∑ b, wβ b := by
  calc (a₀ : ℝ) * ∑ a, wα a = ∑ a, (a₀ : ℝ) * wα a := Finset.mul_sum _ _ _
    _ ≤ ∑ a, (#{b | R a b} : ℝ) * wα a := Finset.sum_le_sum fun a _ => by
        rcases (hα a).eq_or_lt with h | h
        · rw [← h]; simp
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsrc a h) (hα a)
    _ = ∑ a, ∑ b, if R a b then wα a else 0 :=
        Finset.sum_congr rfl fun a _ => card_mul_eq_sum_ite (R a) _
    _ ≤ ∑ a, ∑ b, if R a b then wβ b else 0 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          split_ifs with h
          · exact hwt a b h
          · exact le_rfl
    _ = ∑ b, (#{a | R a b} : ℝ) * wβ b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (card_mul_eq_sum_ite (fun a => R a b) (wβ b)).symm
    _ ≤ ∑ b, (b₀ : ℝ) * wβ b := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast htgt b) (hβ b)
    _ = b₀ * ∑ b, wβ b := (Finset.mul_sum _ _ _).symm

/-! ### Stub counts -/

theorem card_class_ne (Y : Fin n → χ) (u : Fin n) :
    #{r : Fin n × Fin Δ | Y r.1 = Y u ∧ r.1 ≠ u} = Δ * (#{v | Y v = Y u} - 1) := by
  have h1 : (univ.filter fun r : Fin n × Fin Δ => Y r.1 = Y u ∧ r.1 ≠ u) =
      (univ.filter fun v => Y v = Y u ∧ v ≠ u) ×ˢ (univ : Finset (Fin Δ)) := by
    ext r; simp
  have h2 : (univ.filter fun v => Y v = Y u ∧ v ≠ u) =
      (univ.filter fun v => Y v = Y u).erase u := by
    ext v; simp [and_comm]
  rw [h1, Finset.card_product, h2, Finset.card_erase_of_mem (by simp), Finset.card_univ,
    Fintype.card_fin, mul_comm]

theorem card_vertex_ne (t : Fin n × Fin Δ) :
    #{a : Fin n × Fin Δ | a.1 = t.1 ∧ a ≠ t} = Δ - 1 := by
  have h1 : (univ.filter fun a : Fin n × Fin Δ => a.1 = t.1 ∧ a ≠ t) =
      (univ.filter fun a : Fin n × Fin Δ => a.1 = t.1).erase t := by
    ext a; simp [and_comm]
  have h2 : (univ.filter fun a : Fin n × Fin Δ => a.1 = t.1) =
      ({t.1} : Finset (Fin n)) ×ˢ (univ : Finset (Fin Δ)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [h1, Finset.card_erase_of_mem (by simp), h2, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin, one_mul]

theorem card_stubs_at (x : Fin n) : #{t : Fin n × Fin Δ | t.1 = x} = Δ := by
  have : (univ.filter fun t : Fin n × Fin Δ => t.1 = x) =
      ({x} : Finset (Fin n)) ×ˢ (univ : Finset (Fin Δ)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

/-- Stub counts of a right class (no finiteness of the colour type needed). -/
theorem card_stubs_class (Y : Fin n → χ) (c : χ) :
    #{s : Fin n × Fin Δ | Y s.1 = c} = Δ * #{v | Y v = c} := by
  have : (univ.filter fun s : Fin n × Fin Δ => Y s.1 = c) =
      (univ.filter fun v => Y v = c) ×ˢ (univ : Finset (Fin Δ)) := by
    ext s; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Stubs at vertices reached from a set of at most `Δ` stubs: at most `Δ²`. -/
theorem card_reach_le (G F : Fin n × Fin Δ → Fin n) (z : Fin n)
    (hG : #{t : Fin n × Fin Δ | G t = z} ≤ Δ) :
    #{a : Fin n × Fin Δ | ∃ t, G t = z ∧ F t = a.1} ≤ Δ * Δ := by
  set V := (univ.filter fun t : Fin n × Fin Δ => G t = z).image F
  have hV : #V ≤ Δ := Finset.card_image_le.trans hG
  calc #{a : Fin n × Fin Δ | ∃ t, G t = z ∧ F t = a.1}
      ≤ #(V ×ˢ (univ : Finset (Fin Δ))) := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨t, ht, hta⟩ := (Finset.mem_filter.1 ha).2
        exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨t, by simp [ht], hta⟩, mem_univ _⟩
    _ = #V * Δ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ Δ * Δ := Nat.mul_le_mul_right _ hV

theorem card_bad1_le (σ : Cfg n Δ) (x : Fin n) :
    #{b : Fin n × Fin Δ | ∃ t : Fin n × Fin Δ, t.1 = x ∧ (σ t).1 = b.1} ≤ Δ * Δ :=
  card_reach_le (fun t => t.1) (fun t => (σ t).1) x (card_stubs_at x).le

theorem card_bad2_le (σ : Cfg n Δ) (y : Fin n) :
    #{b : Fin n × Fin Δ | ∃ t : Fin n × Fin Δ, t.1 = (σ.symm b).1 ∧ (σ t).1 = y} ≤ Δ * Δ := by
  have h1 : #{b : Fin n × Fin Δ | ∃ t : Fin n × Fin Δ, t.1 = (σ.symm b).1 ∧ (σ t).1 = y} =
      #{a : Fin n × Fin Δ | ∃ r : Fin n × Fin Δ, r.1 = y ∧ (σ.symm r).1 = a.1} := by
    refine Finset.card_equiv σ.symm fun b => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, hty⟩; exact ⟨σ t, hty, by simp [ht]⟩
    · rintro ⟨r, hr, hra⟩; exact ⟨σ.symm r, hra, by simp [hr]⟩
  rw [h1]
  exact card_reach_le (fun t => t.1) (fun r => (σ.symm r).1) y (card_stubs_at y).le

/-! ### Parallel pairs -/

/-- Ordered pairs of distinct stubs at one left vertex matched into one right vertex. -/
def ppSet (σ : Cfg n Δ) : Finset ((Fin n × Fin Δ) × (Fin n × Fin Δ)) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ p.1.1 = p.2.1 ∧ (σ p.1).1 = (σ p.2).1

/-- The number of ordered parallel pairs. -/
def ppairs (σ : Cfg n Δ) : ℕ := #(ppSet σ)

theorem isSimpleCfg_iff_ppairs (σ : Cfg n Δ) : IsSimpleCfg σ ↔ ppairs σ = 0 := by
  rw [ppairs, ppSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨⟨v, k⟩, ⟨v', k'⟩⟩ _ ⟨hne, hv, hσ⟩
    simp only at hv
    subst hv
    exact h v k k' (fun hk => hne (by rw [hk])) hσ
  · intro h v k k' hk hσ
    refine h (mem_univ ((v, k), (v, k'))) ⟨fun he => hk ?_, rfl, hσ⟩
    exact (Prod.mk.inj he).2

/-- Weighted probability that two given distinct stubs land in one right vertex. -/
theorem parallel_pair_weight (Y : Fin n → χ) (w : Cfg n Δ → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (hinv : ∀ (σ : Cfg n Δ) a b, Y a.1 = Y b.1 →
      w (σ.trans (Equiv.swap a b)) = w σ)
    (D₀ : ℕ) (hD : ∀ v, D₀ ≤ #{u | Y u = Y v}) {s s' : Fin n × Fin Δ} (hss : s ≠ s') :
    ((Δ * (D₀ - 1) : ℕ) : ℝ) * ∑ σ : Cfg n Δ, (if (σ s).1 = (σ s').1 then w σ else 0) ≤
      ((Δ - 1 : ℕ) : ℝ) * ∑ σ, w σ := by
  set R : Cfg n Δ → Cfg n Δ → Prop := fun σ τ => (σ s).1 = (σ s').1 ∧
    ∃ r : Fin n × Fin Δ, (Y r.1 = Y (σ s').1 ∧ r.1 ≠ (σ s').1) ∧
      τ = σ.trans (Equiv.swap (σ s') r) with hR
  refine double_count _ w (fun σ => by split_ifs <;> simp [hw σ]) hw R _ _ ?_ ?_ ?_
  · intro σ hσ
    have hbad : (σ s).1 = (σ s').1 := by
      by_contra h; simp [h] at hσ
    refine le_trans ?_ (Finset.card_le_card_of_injOn
      (s := univ.filter fun r : Fin n × Fin Δ => Y r.1 = Y (σ s').1 ∧ r.1 ≠ (σ s').1)
      (fun r => σ.trans (Equiv.swap (σ s') r)) (fun r hr => ?_) (fun r _ r' _ hrr => ?_))
    · rw [card_class_ne Y (σ s').1]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hD _) 1)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hbad, r, hr, rfl⟩
    · have := congrArg (fun τ : Cfg n Δ => τ s') hrr
      simpa using this
  · intro τ
    refine le_trans (Finset.card_le_card_of_injOn
      (t := univ.filter fun a : Fin n × Fin Δ => a.1 = (τ s).1 ∧ a ≠ τ s)
      (fun σ => σ s') (fun σ hσ => ?_) (fun σ hσ σ' hσ' h => ?_)) (card_vertex_ne (τ s)).le
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨hbad, r, ⟨hrY, hr⟩, rfl⟩ := hσ
      have hne : σ s ≠ σ s' := fun h => hss (σ.injective h)
      have hsr : σ s ≠ r := fun h => hr (by rw [← h]; exact hbad)
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne hsr]
      exact ⟨hbad.symm, hne.symm⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
      obtain ⟨-, r, -, hτ⟩ := hσ
      obtain ⟨-, r', -, hτ'⟩ := hσ'
      simp only at h
      have hr : r = τ s' := by rw [hτ]; simp
      have hr' : r' = τ s' := by rw [hτ']; simp
      have e1 : σ = τ.trans (Equiv.swap (σ s') r) := by
        rw [hτ]; ext t : 1; simp only [Equiv.trans_apply, Equiv.swap_apply_self]
      have e2 : σ' = τ.trans (Equiv.swap (σ' s') r') := by
        rw [hτ']; ext t : 1; simp only [Equiv.trans_apply, Equiv.swap_apply_self]
      rw [e1, e2, h, hr, hr']
  · rintro σ τ ⟨hbad, r, ⟨hrY, -⟩, rfl⟩
    rw [if_pos hbad, hinv σ _ _ hrY.symm]

/-! ### The switch -/

theorem switch_apply_of_ne (σ : Cfg n Δ) {s₁ b t : Fin n × Fin Δ} (h1 : t ≠ s₁)
    (h2 : σ t ≠ b) : (σ.trans (Equiv.swap (σ s₁) b)) t = σ t := by
  simp only [Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (σ.injective h)) h2

/-- The switch strictly decreases the set of parallel pairs. -/
theorem switch_lt (σ : Cfg n Δ) {s₁ s₂ b : Fin n × Fin Δ} (hp : (s₁, s₂) ∈ ppSet σ)
    (hb1 : ∀ t : Fin n × Fin Δ, t.1 = s₁.1 → (σ t).1 ≠ b.1)
    (hb2 : ∀ t : Fin n × Fin Δ, t.1 = (σ.symm b).1 → (σ t).1 ≠ (σ s₁).1) :
    ppairs (σ.trans (Equiv.swap (σ s₁) b)) < ppairs σ := by
  set τ := σ.trans (Equiv.swap (σ s₁) b) with hτdef
  obtain ⟨h12, hv12, hσ12⟩ := (Finset.mem_filter.1 hp).2
  have hσt₀ : σ (σ.symm b) = b := σ.apply_symm_apply b
  have hx : (σ.symm b).1 ≠ s₁.1 := fun h => hb2 s₁ h.symm rfl
  have hτs₁ : τ s₁ = b := by simp [τ]
  have hτt₀ : τ (σ.symm b) = σ s₁ := by simp [τ]
  have hτ : ∀ t, t ≠ s₁ → t ≠ σ.symm b → τ t = σ t := by
    intro t h1 h2
    refine switch_apply_of_ne σ h1 fun h => h2 ?_
    rw [← h]; simp
  have hsub : ppSet τ ⊆ ppSet σ := by
    rintro ⟨u, u'⟩ hu
    obtain ⟨hne, hv, hτu⟩ := (Finset.mem_filter.1 hu).2
    simp only at hne hv hτu
    refine Finset.mem_filter.2 ⟨mem_univ _, hne, hv, ?_⟩
    simp only
    by_cases hu1 : u = s₁
    · exfalso
      subst hu1
      have hu't : u' ≠ σ.symm b := fun h => hx (by rw [← h, ← hv])
      rw [hτs₁, hτ u' (Ne.symm hne) hu't] at hτu
      exact hb1 u' hv.symm hτu.symm
    by_cases hu'1 : u' = s₁
    · exfalso
      subst hu'1
      have hut : u ≠ σ.symm b := fun h => hx (by rw [← h, hv])
      rw [hτs₁, hτ u hne hut] at hτu
      exact hb1 u hv hτu
    by_cases hut : u = σ.symm b
    · exfalso
      have hu't : u' ≠ σ.symm b := fun h => hne (by rw [hut, h])
      rw [hut, hτt₀, hτ u' hu'1 hu't] at hτu
      rw [hut] at hv
      exact hb2 u' hv.symm hτu.symm
    by_cases hu't : u' = σ.symm b
    · exfalso
      rw [hu't, hτt₀, hτ u hu1 hut] at hτu
      rw [hu't] at hv
      exact hb2 u hv hτu
    rw [hτ u hu1 hut, hτ u' hu'1 hu't] at hτu
    exact hτu
  have hnot : (s₁, s₂) ∉ ppSet τ := by
    intro h
    obtain ⟨-, -, hτ12⟩ := (Finset.mem_filter.1 h).2
    have hs₂t : s₂ ≠ σ.symm b := fun h => hx (by rw [← h, ← hv12])
    simp only at hτ12
    rw [hτs₁, hτ s₂ (Ne.symm h12) hs₂t] at hτ12
    exact hb1 s₂ hv12.symm hτ12.symm
  exact Finset.card_lt_card ⟨hsub, fun h => hnot (h hp)⟩

/-- Valid targets of the switch at the duplicated stub `s₁`. -/
def validSet (Y : Fin n → χ) (σ : Cfg n Δ) (s₁ : Fin n × Fin Δ) : Finset (Fin n × Fin Δ) :=
  univ.filter fun b => Y b.1 = Y (σ s₁).1 ∧ (∀ t : Fin n × Fin Δ, t.1 = s₁.1 → (σ t).1 ≠ b.1) ∧
    ∀ t : Fin n × Fin Δ, t.1 = (σ.symm b).1 → (σ t).1 ≠ (σ s₁).1

theorem card_validSet_ge (Y : Fin n → χ) (σ : Cfg n Δ) (s₁ : Fin n × Fin Δ) (D₀ : ℕ)
    (hD : ∀ v, D₀ ≤ #{u | Y u = Y v}) :
    Δ * D₀ - 2 * (Δ * Δ) ≤ #(validSet Y σ s₁) := by
  set C := univ.filter fun b : Fin n × Fin Δ => Y b.1 = Y (σ s₁).1
  set B1 := univ.filter fun b : Fin n × Fin Δ =>
    ∃ t : Fin n × Fin Δ, t.1 = s₁.1 ∧ (σ t).1 = b.1
  set B2 := univ.filter fun b : Fin n × Fin Δ =>
    ∃ t : Fin n × Fin Δ, t.1 = (σ.symm b).1 ∧ (σ t).1 = (σ s₁).1
  have hC : Δ * D₀ ≤ #C := by
    have := card_stubs_class (Δ := Δ) Y (Y (σ s₁).1)
    rw [this]
    exact Nat.mul_le_mul_left _ (hD _)
  have hsub : C ⊆ validSet Y σ s₁ ∪ B1 ∪ B2 := by
    intro b hb
    have hbY := (Finset.mem_filter.1 hb).2
    by_cases h1 : b ∈ B1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    by_cases h2 : b ∈ B2
    · exact Finset.mem_union_right _ h2
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [B1, B2, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at h1 h2
    exact Finset.mem_filter.2 ⟨mem_univ _, hbY, fun t ht h => h1 t ht h,
      fun t ht h => h2 t ht h⟩
  have h1 : #B1 ≤ Δ * Δ := card_bad1_le σ s₁.1
  have h2 : #B2 ≤ Δ * Δ := card_bad2_le σ (σ s₁).1
  have := Finset.card_le_card hsub
  have h3 := Finset.card_union_le (validSet Y σ s₁ ∪ B1) B2
  have h4 := Finset.card_union_le (validSet Y σ s₁) B1
  omega

/-- **One switching step**: `(Δ D₀ - 2Δ²) U_j ≤ n Δ³ L_j` for `j ≥ 1`. -/
theorem switch_step (Y : Fin n → χ) (w : Cfg n Δ → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hinv : ∀ (σ : Cfg n Δ) a b, Y a.1 = Y b.1 → w (σ.trans (Equiv.swap a b)) = w σ)
    (D₀ : ℕ) (hD : ∀ v, D₀ ≤ #{u | Y u = Y v}) (j : ℕ) (hj : 1 ≤ j) :
    ((Δ * D₀ - 2 * (Δ * Δ) : ℕ) : ℝ) * ∑ σ : Cfg n Δ, (if ppairs σ = j then w σ else 0) ≤
      ((n * Δ * (Δ * Δ) : ℕ) : ℝ) * ∑ σ : Cfg n Δ, (if ppairs σ < j then w σ else 0) := by
  set R : Cfg n Δ → Cfg n Δ → Prop := fun σ τ => ppairs σ = j ∧
    ∃ s₁ s₂ b : Fin n × Fin Δ, (s₁, s₂) ∈ ppSet σ ∧ b ∈ validSet Y σ s₁ ∧
      τ = σ.trans (Equiv.swap (σ s₁) b) with hR
  refine double_count _ _ (fun σ => by split_ifs <;> simp [hw σ])
    (fun σ => by split_ifs <;> simp [hw σ]) R _ _ ?_ ?_ ?_
  · intro σ hσ
    have hj' : ppairs σ = j := by
      by_contra h; simp [h] at hσ
    obtain ⟨⟨s₁, s₂⟩, hp⟩ : (ppSet σ).Nonempty := by
      rw [← Finset.card_pos]; unfold ppairs at hj'; omega
    refine (card_validSet_ge Y σ s₁ D₀ hD).trans (Finset.card_le_card_of_injOn
      (fun b => σ.trans (Equiv.swap (σ s₁) b)) (fun b hb => ?_) (fun b _ b' _ hbb => ?_))
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj', s₁, s₂, b, hp, hb, rfl⟩
    · have := congrArg (fun τ : Cfg n Δ => τ s₁) hbb
      simpa using this
  · intro τ
    set P := univ.filter fun p : (Fin n × Fin Δ) × (Fin n × Fin Δ) =>
      ∃ t : Fin n × Fin Δ, t.1 = p.1.1 ∧ (τ t).1 = p.2.1
    have hP : #P ≤ n * Δ * (Δ * Δ) := by
      have e : #P = ∑ s : Fin n × Fin Δ,
          #{a : Fin n × Fin Δ | ∃ t : Fin n × Fin Δ, t.1 = s.1 ∧ (τ t).1 = a.1} := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_filter]
      rw [e]
      calc ∑ s : Fin n × Fin Δ,
            #{a : Fin n × Fin Δ | ∃ t : Fin n × Fin Δ, t.1 = s.1 ∧ (τ t).1 = a.1}
          ≤ ∑ _s : Fin n × Fin Δ, Δ * Δ :=
            Finset.sum_le_sum fun s _ => card_bad1_le τ s.1
        _ = n * Δ * (Δ * Δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
    refine le_trans (Finset.card_le_card (t := P.image fun p => τ.trans (Equiv.swap p.2 (τ p.1)))
      ?_) (Finset.card_image_le.trans hP)
    intro σ hσ
    have hσ' : R σ τ := by simpa using hσ
    obtain ⟨-, s₁, s₂, b, hp, hb, rfl⟩ := hσ'
    obtain ⟨h12, hv12, hσ12⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨-, hb1, -⟩ := (Finset.mem_filter.1 hb).2
    refine Finset.mem_image.2 ⟨(s₁, σ s₁), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨mem_univ _, s₂, hv12.symm, ?_⟩
      have hs₂b : σ s₂ ≠ b := fun h => hb1 s₂ hv12.symm (by rw [h])
      simp only
      rw [switch_apply_of_ne σ (Ne.symm h12) hs₂b]
      exact hσ12.symm
    · ext t : 1
      simp
  · rintro σ τ ⟨hj', s₁, s₂, b, hp, hb, rfl⟩
    obtain ⟨hY, hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    have hlt := switch_lt σ hp hb1 hb2
    rw [if_pos hj', if_pos (by omega), hinv σ _ _ hY.symm]

/-! ### Markov's bound for the number of parallel pairs -/

theorem card_pairs_le :
    #{p : (Fin n × Fin Δ) × (Fin n × Fin Δ) | p.1 ≠ p.2 ∧ p.1.1 = p.2.1} ≤ n * Δ * Δ := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc ∑ s : Fin n × Fin Δ, ∑ s' : Fin n × Fin Δ, (if s ≠ s' ∧ s.1 = s'.1 then 1 else 0)
      ≤ ∑ _s : Fin n × Fin Δ, Δ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.card_filter]
        refine (Finset.card_le_card ?_).trans (card_stubs_at (Δ := Δ) s.1).le
        intro s' hs'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
        exact hs'.2.symm
    _ = n * Δ * Δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

theorem ppairs_weight_le (Y : Fin n → χ) (w : Cfg n Δ → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (hinv : ∀ (σ : Cfg n Δ) a b, Y a.1 = Y b.1 →
      w (σ.trans (Equiv.swap a b)) = w σ)
    (hΔ : 1 ≤ Δ) (D₀ : ℕ) (hD₀ : 1 ≤ D₀) (hD : ∀ v, D₀ ≤ #{u | Y u = Y v}) :
    ((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ ≤ (n * Δ * Δ : ℝ) * ∑ σ, w σ := by
  set pairs := univ.filter fun p : (Fin n × Fin Δ) × (Fin n × Fin Δ) =>
    p.1 ≠ p.2 ∧ p.1.1 = p.2.1
  have hsplit : ∀ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ =
      ∑ p ∈ pairs, if (σ p.1).1 = (σ p.2).1 then w σ else 0 := by
    intro σ
    have hpp : ppSet σ = pairs.filter (fun p => (σ p.1).1 = (σ p.2).1) := by
      ext p; simp [ppSet, pairs, and_assoc]
    rw [ppairs, hpp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hW : 0 ≤ ∑ σ, w σ := Finset.sum_nonneg fun σ _ => hw σ
  have hpair : ∀ p ∈ pairs, ((D₀ : ℝ) - 1) *
      ∑ σ : Cfg n Δ, (if (σ p.1).1 = (σ p.2).1 then w σ else 0) ≤ ∑ σ, w σ := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.1
    have h := parallel_pair_weight Y w hw hinv D₀ hD hne
    have hc1 : ((Δ * (D₀ - 1) : ℕ) : ℝ) = (Δ : ℝ) * ((D₀ : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hD₀, Nat.cast_one]
    have hc2 : ((Δ - 1 : ℕ) : ℝ) ≤ Δ := by
      exact_mod_cast Nat.sub_le Δ 1
    rw [hc1] at h
    have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have h2 : (Δ : ℝ) * (((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ,
        (if (σ p.1).1 = (σ p.2).1 then w σ else 0)) ≤ (Δ : ℝ) * ∑ σ, w σ := by
      calc (Δ : ℝ) * (((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ,
            (if (σ p.1).1 = (σ p.2).1 then w σ else 0))
          = (Δ : ℝ) * ((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ,
            (if (σ p.1).1 = (σ p.2).1 then w σ else 0) := by ring
        _ ≤ ((Δ - 1 : ℕ) : ℝ) * ∑ σ, w σ := h
        _ ≤ (Δ : ℝ) * ∑ σ, w σ := mul_le_mul_of_nonneg_right hc2 hW
    exact le_of_mul_le_mul_left h2 hΔ'
  calc ((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ
      = ∑ p ∈ pairs, ((D₀ : ℝ) - 1) *
          ∑ σ : Cfg n Δ, (if (σ p.1).1 = (σ p.2).1 then w σ else 0) := by
        simp_rw [hsplit]
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _p ∈ pairs, ∑ σ, w σ := Finset.sum_le_sum hpair
    _ = (#pairs : ℝ) * ∑ σ, w σ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n * Δ * Δ : ℝ) * ∑ σ, w σ := by
        refine mul_le_mul_of_nonneg_right ?_ hW
        exact_mod_cast card_pairs_le

/-! ### The simplicity fraction -/

/-- **Simplicity fraction** (PORTS §5, paragraph 2, with `C = 2Δ²/ξ`): for right classes of
linear size, simple configurations carry a fixed fraction of any nonnegative weight that is
invariant under swapping right stubs inside a class. -/
theorem simple_fraction_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (Y : Fin n → χ) (w : Cfg n Δ → ℝ),
      (∀ σ, 0 ≤ w σ) →
      (∀ (σ : Cfg n Δ) a b, Y a.1 = Y b.1 → w (σ.trans (Equiv.swap a b)) = w σ) →
      (∀ v, ξ * n ≤ #{u | Y u = Y v}) →
      c * ∑ σ, w σ ≤ ∑ σ, if IsSimpleCfg σ then w σ else 0 := by
  set C : ℝ := 2 * (Δ : ℝ) ^ 2 / ξ with hC
  set J : ℕ := ⌈4 * (Δ : ℝ) ^ 2 / ξ⌉₊ with hJ
  have hC0 : 0 ≤ C := by positivity
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  refine ⟨1 / (2 * (1 + C) ^ J), by positivity, ⌈(4 * (Δ : ℝ) + 2) / ξ⌉₊, ?_⟩
  intro n hn Y w hw hinv hcls
  have hnξ : 4 * (Δ : ℝ) + 2 ≤ ξ * n := by
    have := Nat.ceil_le.1 hn
    rw [div_le_iff₀ hξ] at this
    linarith
  set D₀ : ℕ := ⌈ξ * n⌉₊ with hD₀def
  have hD : ∀ v, D₀ ≤ #{u | Y u = Y v} := fun v => Nat.ceil_le.2 (hcls v)
  have hD₀ : ξ * n ≤ D₀ := Nat.le_ceil _
  have hD₀4 : 4 * (Δ : ℝ) + 2 ≤ D₀ := hnξ.trans hD₀
  have hD₀1 : 1 ≤ D₀ := by
    have : (1 : ℝ) ≤ D₀ := by linarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by
    have h1 : 0 < ξ * n := by linarith
    exact pos_of_mul_pos_right h1 hξ.le
  set W := ∑ σ, w σ with hWdef
  have hW : 0 ≤ W := Finset.sum_nonneg fun σ _ => hw σ
  set L : ℕ → ℝ := fun j => ∑ σ : Cfg n Δ, if ppairs σ < j then w σ else 0 with hLdef
  set U : ℕ → ℝ := fun j => ∑ σ : Cfg n Δ, if ppairs σ = j then w σ else 0 with hUdef
  have hL0 : ∀ j, 0 ≤ L j := fun j =>
    Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [hw σ]
  have hU0 : ∀ j, 0 ≤ U j := fun j =>
    Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [hw σ]
  have hLU : ∀ j, L (j + 1) = L j + U j := by
    intro j
    simp only [hLdef, hUdef]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : ppairs σ < j
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : ppairs σ = j
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  have hL1 : L 1 = ∑ σ, if IsSimpleCfg σ then w σ else 0 := by
    simp only [hLdef]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isSimpleCfg_iff_ppairs]
    by_cases h : ppairs σ = 0
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  -- one switching step
  have hstep : ∀ j, 1 ≤ j → U j ≤ C * L j := by
    intro j hj
    have h := switch_step Y w hw hinv D₀ hD j hj
    have hle : 2 * (Δ * Δ) ≤ Δ * D₀ := by
      have : (2 : ℝ) * (Δ * Δ) ≤ Δ * D₀ := by nlinarith
      exact_mod_cast this
    have ha : ((Δ * D₀ - 2 * (Δ * Δ) : ℕ) : ℝ) = (Δ : ℝ) * D₀ - 2 * (Δ * Δ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hb : ((n * Δ * (Δ * Δ) : ℕ) : ℝ) = (n : ℝ) * Δ * (Δ * Δ) := by push_cast; ring
    rw [ha, hb] at h
    have hpos : (0 : ℝ) < Δ * D₀ / 2 := by positivity
    have hnD : (n : ℝ) * Δ * (Δ * Δ) ≤ Δ * D₀ / 2 * C := by
      have e : (Δ : ℝ) * D₀ / 2 * C = (Δ : ℝ) ^ 3 * (D₀ / ξ) := by
        rw [hC]; field_simp
      have hnd : (n : ℝ) ≤ D₀ / ξ := by rw [le_div_iff₀ hξ]; linarith
      rw [e]
      have : (n : ℝ) * Δ * (Δ * Δ) = (Δ : ℝ) ^ 3 * n := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hnd (by positivity)
    have key : (Δ * D₀ / 2 : ℝ) * U j ≤ (Δ * D₀ / 2) * (C * L j) := by
      calc (Δ * D₀ / 2 : ℝ) * U j ≤ ((Δ : ℝ) * D₀ - 2 * (Δ * Δ)) * U j :=
            mul_le_mul_of_nonneg_right (by nlinarith) (hU0 j)
        _ ≤ (n : ℝ) * Δ * (Δ * Δ) * L j := h
        _ ≤ (Δ * D₀ / 2 * C) * L j := mul_le_mul_of_nonneg_right hnD (hL0 j)
        _ = (Δ * D₀ / 2) * (C * L j) := by ring
    exact le_of_mul_le_mul_left key hpos
  -- iteration
  have hiter : ∀ k, L (k + 1) ≤ (1 + C) ^ k * L 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hLU (k + 1)]
      have := hstep (k + 1) (by omega)
      calc L (k + 1) + U (k + 1) ≤ (1 + C) * L (k + 1) := by linarith
        _ ≤ (1 + C) * ((1 + C) ^ k * L 1) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 + C) ^ (k + 1) * L 1 := by ring
  -- Markov
  have hmark : W - L (J + 1) ≤ (∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ) / (J + 1) := by
    simp only [hWdef, hLdef]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    by_cases h : ppairs σ < J + 1
    · rw [if_pos h, sub_self]; exact div_nonneg (mul_nonneg (by positivity) (hw σ)) hJ1.le
    · rw [if_neg h, sub_zero, le_div_iff₀ hJ1]
      have : (J : ℝ) + 1 ≤ ppairs σ := by exact_mod_cast (not_lt.1 h)
      nlinarith [hw σ]
  have hpp := ppairs_weight_le Y w hw hinv hΔ D₀ hD₀1 hD
  have hpp' : ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ ≤ C * W := by
    have hD1 : (ξ * n) / 2 ≤ (D₀ : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < ξ * n / 2 := by positivity
    have hS : 0 ≤ ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (by positivity) (hw σ)
    have h1 : (ξ * n / 2) * ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ ≤ (ξ * n / 2) * (C * W) := by
      calc (ξ * n / 2) * ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ
          ≤ ((D₀ : ℝ) - 1) * ∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ :=
            mul_le_mul_of_nonneg_right hD1 hS
        _ ≤ (n * Δ * Δ : ℝ) * W := hpp
        _ = (ξ * n / 2) * (C * W) := by rw [hC]; field_simp
    exact le_of_mul_le_mul_left h1 hpos
  have hJbig : 4 * (Δ : ℝ) ^ 2 / ξ ≤ J := Nat.le_ceil _
  have hhalf : W / 2 ≤ L (J + 1) := by
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have h2 : C * W / ((J : ℝ) + 1) ≤ W / 2 := by
      rw [div_le_div_iff₀ hJ1 (by norm_num)]
      have : 2 * C ≤ (J : ℝ) + 1 := by
        have e : 2 * C = 4 * (Δ : ℝ) ^ 2 / ξ := by rw [hC]; ring
        linarith
      nlinarith
    have h3 : (∑ σ : Cfg n Δ, (ppairs σ : ℝ) * w σ) / (J + 1) ≤ C * W / ((J : ℝ) + 1) :=
      div_le_div_of_nonneg_right hpp' hJ1.le
    linarith
  rw [← hL1]
  have hpowpos : (0 : ℝ) < (1 + C) ^ J := by positivity
  have := hiter J
  calc 1 / (2 * (1 + C) ^ J) * W = (W / 2) / (1 + C) ^ J := by field_simp
    _ ≤ L (J + 1) / (1 + C) ^ J := div_le_div_of_nonneg_right hhalf hpowpos.le
    _ ≤ L 1 := by rw [div_le_iff₀ hpowpos]; linarith

end

end Potts.Hardness.Ports.AsymMoments
