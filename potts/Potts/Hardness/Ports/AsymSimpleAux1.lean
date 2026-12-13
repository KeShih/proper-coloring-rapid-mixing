import Potts.Hardness.Ports.AsymDefs

/-! # Simplicity under the regular tilt, part 1: weights and the switching step

Helpers for `simple_tilt_lower` (PORTS §5).

* The two-replica weight in joint colours (`jointW`) and `cfgZ σ ^ 2 = Σ_{X,Y} jointW`.
* Parallel pairs (`ppCount`) and `IsSimpleCfg σ ↔ ppCount σ = 0`.
* Colour-invariant weights (`ColourInv`): invariance under exchanging the partners of two
  left stubs of equal left colour and under right-colour-preserving relabelings.
* The switching step: with linear left colour classes,
  `U_j ≤ (2Δ²/ξ) Σ_{k<j} U_k` for `U_k` the mass of configurations with `k` parallel pairs.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymSimple

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q : ℕ} {B : ℝ}

/-! ### Two-replica weight in joint colours -/

/-- Two-replica weight in joint colours `X = (x₁, x₂)`, `Y = (y₁, y₂)`. -/
def jointW (q : ℕ) (B : ℝ) (σ : Cfg n Δ) (X Y : Fin n → Fin q × Fin q) : ℝ :=
  ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1)

theorem jointW_pairSpin (σ : Cfg n Δ) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    jointW q B σ (pairSpin x₁ x₂) (pairSpin y₁ y₂) =
      cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ := by
  unfold jointW cfgWeight
  rw [← Finset.prod_mul_distrib]
  rfl

theorem jointW_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) (X Y : Fin n → Fin q × Fin q) :
    0 ≤ jointW q B σ X Y :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Kt_nonneg hB _ _) (Kt_nonneg hB _ _)

theorem sum_pairSpin {M : Type*} [AddCommMonoid M] (f : (Fin n → Fin q × Fin q) → M) :
    ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, f (pairSpin x₁ x₂) = ∑ X, f X := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin n → Fin q) × (Fin n → Fin q) ≃ (Fin n → Fin q × Fin q) :=
    { toFun := fun p => pairSpin p.1 p.2
      invFun := fun X => (fun v => (X v).1, fun v => (X v).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem cfgZ_sq (σ : Cfg n Δ) :
    cfgZ q B σ ^ 2 =
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, jointW q B σ X Y := by
  calc cfgZ q B σ ^ 2
      = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
          ∑ y₂ : Fin n → Fin q, jointW q B σ (pairSpin x₁ x₂) (pairSpin y₁ y₂) := by
        simp only [jointW_pairSpin]
        unfold cfgZ
        rw [sq]
        simp only [Finset.sum_mul_sum]
    _ = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q, jointW q B σ X Y := by
        rw [← sum_pairSpin (fun X => ∑ Y : Fin n → Fin q × Fin q, jointW q B σ X Y)]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        exact sum_pairSpin (fun Y => jointW q B σ (pairSpin x₁ x₂) Y)

theorem tilt2_eq (P : Cfg n Δ → Prop) :
    tilt2 q B P = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      ∑ σ, if P σ then jointW q B σ X Y else 0 := by
  unfold tilt2
  have h : ∀ σ : Cfg n Δ, (if P σ then cfgZ q B σ ^ 2 else 0) =
      ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
        if P σ then jointW q B σ X Y else 0 := by
    intro σ; split_ifs <;> simp [cfgZ_sq]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]

/-! ### Parallel pairs -/

/-- Number of unordered parallel pairs: stubs `k < k'` of one left vertex matched into the
same right vertex. -/
def ppCount (σ : Cfg n Δ) : ℕ :=
  #{p : Fin n × Fin Δ × Fin Δ | p.2.1 < p.2.2 ∧ (σ (p.1, p.2.1)).1 = (σ (p.1, p.2.2)).1}

theorem isSimpleCfg_iff (σ : Cfg n Δ) : IsSimpleCfg σ ↔ ppCount σ = 0 := by
  unfold IsSimpleCfg ppCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨v, k, k'⟩ - ⟨hlt, heq⟩
    exact h v k k' (ne_of_lt hlt) heq
  · intro h v k k' hne heq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h (Finset.mem_univ (v, k, k')) ⟨hlt, heq⟩
    · exact h (Finset.mem_univ (v, k', k)) ⟨hlt, heq.symm⟩

/-! ### Colour-invariant weights -/

/-- Linear vertex classes: every nonempty colour class has at least `ξ n` vertices. -/
def VGood {χ χ' : Type*} (ξ : ℝ) (X : Fin n → χ) (Y : Fin n → χ') : Prop :=
  (∀ v, ξ * n ≤ (#{v' | X v' = X v} : ℝ)) ∧ ∀ w, ξ * n ≤ (#{w' | Y w' = Y w} : ℝ)

/-- A nonnegative weight on configurations invariant under exchanging the partners of two
left stubs of equal left colour, and under right-colour-preserving relabelings of right
stubs. -/
structure ColourInv {χ χ' : Type*} (X : Fin n → χ) (Y : Fin n → χ') (W : Cfg n Δ → ℝ) :
    Prop where
  nonneg : ∀ σ, 0 ≤ W σ
  swap : ∀ σ (s t : Fin n × Fin Δ), X s.1 = X t.1 → W ((Equiv.swap s t).trans σ) = W σ
  right : ∀ σ (π : Equiv.Perm (Fin n × Fin Δ)), (∀ r, Y (π r).1 = Y r.1) → W (σ.trans π) = W σ

theorem jointW_swap (σ : Cfg n Δ) (X Y : Fin n → Fin q × Fin q) {s t : Fin n × Fin Δ}
    (hst : X s.1 = X t.1) : jointW q B ((Equiv.swap s t).trans σ) X Y = jointW q B σ X Y := by
  have hX : ∀ u, X ((Equiv.swap s t) u).1 = X u.1 := by
    intro u
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hst.symm
    · subst h2; exact hst
    · rfl
  unfold jointW
  calc ∏ u, tensor (Kt q B) (Kt q B) (X u.1) (Y (((Equiv.swap s t).trans σ) u).1)
      = ∏ u, tensor (Kt q B) (Kt q B) (X ((Equiv.swap s t) u).1)
          (Y (σ ((Equiv.swap s t) u)).1) := by
        simp only [hX, Equiv.trans_apply]
    _ = ∏ u, tensor (Kt q B) (Kt q B) (X u.1) (Y (σ u).1) :=
        Equiv.prod_comp (Equiv.swap s t) (fun u => tensor (Kt q B) (Kt q B) (X u.1) (Y (σ u).1))

theorem jointW_right (σ : Cfg n Δ) (X Y : Fin n → Fin q × Fin q)
    (π : Equiv.Perm (Fin n × Fin Δ)) (hπ : ∀ r, Y (π r).1 = Y r.1) :
    jointW q B (σ.trans π) X Y = jointW q B σ X Y := by
  unfold jointW
  simp only [Equiv.trans_apply, hπ]

theorem colourInv_jointW (hB : 0 ≤ B) (X Y : Fin n → Fin q × Fin q) :
    ColourInv (Δ := Δ) X Y (fun σ => jointW q B σ X Y) where
  nonneg σ := jointW_nonneg hB σ X Y
  swap σ _ _ hst := jointW_swap σ X Y hst
  right σ π hπ := jointW_right σ X Y π hπ

/-! ### The switching step -/

/-- A valid switch strictly decreases the number of parallel pairs. `s` is a duplicated stub
(its partner vertex `(σ s).1` is also hit by `s₂` at the same left vertex), `t.1` is not a
left neighbour of `(σ s).1`, and `(σ t).1` is not a right neighbour of `s.1`. -/
theorem ppCount_swap_lt (σ : Cfg n Δ) {s t s₂ : Fin n × Fin Δ}
    (hs₂ : s₂.1 = s.1) (hss₂ : s₂ ≠ s) (hdup : (σ s₂).1 = (σ s).1)
    (ht : ∀ k, (σ (t.1, k)).1 ≠ (σ s).1) (hs : ∀ k, (σ (s.1, k)).1 ≠ (σ t).1) :
    ppCount ((Equiv.swap s t).trans σ) < ppCount σ := by
  have hs₂eq : ((s.1, s₂.2) : Fin n × Fin Δ) = s₂ := by rw [← hs₂]
  have hxx : s.1 ≠ t.1 := by
    intro h
    apply ht s₂.2
    rw [← h, hs₂eq, hdup]
  have e1 : ∀ u, ((Equiv.swap s t).trans σ) u = σ (Equiv.swap s t u) := fun _ => rfl
  have hσ's : ((Equiv.swap s t).trans σ) s = σ t := by rw [e1, Equiv.swap_apply_left]
  have hσ't : ((Equiv.swap s t).trans σ) t = σ s := by rw [e1, Equiv.swap_apply_right]
  have hσ'o : ∀ u, u ≠ s → u ≠ t → ((Equiv.swap s t).trans σ) u = σ u := fun u h1 h2 => by
    rw [e1, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs_case : ∀ u' : Fin n × Fin Δ, u'.1 = s.1 → u' ≠ s →
      (((Equiv.swap s t).trans σ) s).1 ≠ (((Equiv.swap s t).trans σ) u').1 := by
    intro u' h1 h2
    have h3 : u' ≠ t := fun h => hxx (by rw [← h1, h])
    rw [hσ's, hσ'o u' h2 h3]
    intro h
    apply hs u'.2
    rw [show ((s.1, u'.2) : Fin n × Fin Δ) = u' by rw [← h1]]
    exact h.symm
  have ht_case : ∀ u' : Fin n × Fin Δ, u'.1 = t.1 → u' ≠ t →
      (((Equiv.swap s t).trans σ) t).1 ≠ (((Equiv.swap s t).trans σ) u').1 := by
    intro u' h1 h2
    have h3 : u' ≠ s := fun h => hxx (by rw [← h, h1])
    rw [hσ't, hσ'o u' h3 h2]
    intro h
    apply ht u'.2
    rw [show ((t.1, u'.2) : Fin n × Fin Δ) = u' by rw [← h1]]
    exact h.symm
  have key : ∀ u u' : Fin n × Fin Δ, u.1 = u'.1 → u ≠ u' →
      (((Equiv.swap s t).trans σ) u).1 = (((Equiv.swap s t).trans σ) u').1 →
        (σ u).1 = (σ u').1 := by
    intro u u' h1 h2 h
    by_cases hu : u = s
    · subst hu; exact absurd h (hs_case u' h1.symm (Ne.symm h2))
    by_cases hu' : u' = s
    · subst hu'; exact absurd h.symm (hs_case u h1 h2)
    by_cases hut : u = t
    · subst hut; exact absurd h (ht_case u' h1.symm (Ne.symm h2))
    by_cases hut' : u' = t
    · subst hut'; exact absurd h.symm (ht_case u h1 h2)
    rwa [hσ'o u hu hut, hσ'o u' hu' hut'] at h
  unfold ppCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · have hne2 : s.2 ≠ s₂.2 := fun h => hss₂ (Prod.ext hs₂ h.symm)
    have hval : (σ (s.1, s.2)).1 = (σ (s.1, s₂.2)).1 := by rw [hs₂eq, hdup]
    have hval' : (((Equiv.swap s t).trans σ) (s.1, s.2)).1 ≠
        (((Equiv.swap s t).trans σ) (s.1, s₂.2)).1 := by
      rw [hs₂eq]; exact hs_case s₂ hs₂ hss₂
    rcases lt_or_gt_of_ne hne2 with hlt | hlt
    · refine ⟨(s.1, s.2, s₂.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hval⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ => hval'
    · refine ⟨(s.1, s₂.2, s.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hval.symm⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ h => hval' h.symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, key (p.1, p.2.1) (p.1, p.2.2) rfl
      (fun h => (ne_of_lt hp.1) (Prod.mk.inj h).2) hp.2⟩

/-- Stubs of a vertex class: `#{s | X s.1 = c} = Δ · #{v | X v = c}`. -/
theorem card_stub_class {χ : Type*} (X : Fin n → χ) (c : χ) :
    #{s : Fin n × Fin Δ | X s.1 = c} = #{v | X v = c} * Δ := by
  have : (univ.filter fun s : Fin n × Fin Δ => X s.1 = c) =
      (univ.filter fun v => X v = c) ×ˢ (univ : Finset (Fin Δ)) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Valid switching partners of the stub `s`. -/
def Valid {χ : Type*} (X : Fin n → χ) (σ : Cfg n Δ) (s t : Fin n × Fin Δ) : Prop :=
  X t.1 = X s.1 ∧ (∀ k, (σ (t.1, k)).1 ≠ (σ s).1) ∧ ∀ k, (σ (s.1, k)).1 ≠ (σ t).1

/-- **Forward count**: with linear left classes, at least `Δ ξ n - 2Δ²` partners `t` are valid
for any stub `s`. -/
theorem card_valid_ge {χ : Type*} {ξ : ℝ} (σ : Cfg n Δ) (X : Fin n → χ)
    (hX : ∀ v, ξ * n ≤ (#{v' | X v' = X v} : ℝ)) (s : Fin n × Fin Δ) :
    (Δ : ℝ) * (ξ * n) - 2 * (Δ : ℝ) ^ 2 ≤ (#{t | Valid X σ s t} : ℝ) := by
  set A := univ.filter (fun t : Fin n × Fin Δ => X t.1 = X s.1) with hAdef
  set V := univ.filter (fun t : Fin n × Fin Δ => Valid X σ s t) with hVdef
  set B1 := (univ.image (fun k : Fin Δ => (σ.symm ((σ s).1, k)).1)) ×ˢ
    (univ : Finset (Fin Δ)) with hB1def
  set B2 := ((univ.image (fun k : Fin Δ => (σ (s.1, k)).1)) ×ˢ
    (univ : Finset (Fin Δ))).image σ.symm with hB2def
  have hsub : A ⊆ V ∪ B1 ∪ B2 := by
    intro t ht
    have hXt : X t.1 = X s.1 := (Finset.mem_filter.1 ht).2
    by_cases h1 : ∃ k, (σ (t.1, k)).1 = (σ s).1
    · obtain ⟨k, hk⟩ := h1
      apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(σ (t.1, k)).2, mem_univ _, ?_⟩,
        mem_univ _⟩
      have : (((σ s).1, (σ (t.1, k)).2) : Fin n × Fin Δ) = σ (t.1, k) := by rw [← hk]
      rw [this, Equiv.symm_apply_apply]
    by_cases h2 : ∃ k, (σ (s.1, k)).1 = (σ t).1
    · obtain ⟨k, hk⟩ := h2
      apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨σ t, Finset.mem_product.2
        ⟨Finset.mem_image.2 ⟨k, mem_univ _, hk⟩, mem_univ _⟩, Equiv.symm_apply_apply σ t⟩
    push Not at h1 h2
    apply Finset.mem_union_left; apply Finset.mem_union_left
    exact Finset.mem_filter.2 ⟨mem_univ _, hXt, h1, h2⟩
  have hB1 : #B1 ≤ Δ * Δ := by
    rw [hB1def, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
  have hB2 : #B2 ≤ Δ * Δ := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
  have hAc : #A ≤ #V + Δ * Δ + Δ * Δ := by
    calc #A ≤ #(V ∪ B1 ∪ B2) := Finset.card_le_card hsub
      _ ≤ #(V ∪ B1) + #B2 := Finset.card_union_le _ _
      _ ≤ #V + #B1 + #B2 := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := by omega
  have hA : #A = #{v | X v = X s.1} * Δ := card_stub_class X (X s.1)
  have h1 : (#A : ℝ) ≤ #V + Δ * Δ + Δ * Δ := by exact_mod_cast hAc
  have h2 : (#A : ℝ) = (#{v | X v = X s.1} : ℝ) * Δ := by exact_mod_cast hA
  have h3 := hX s.1
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  nlinarith

/-- The inverse set of a switch output `σ'`: pairs `(s, t)` such that some stub `s₂` at the
left vertex of `s` is matched into the right vertex of `σ' t`. -/
def InvSet (σ' : Cfg n Δ) (p : (Fin n × Fin Δ) × (Fin n × Fin Δ)) : Prop :=
  ∃ s₂ : Fin n × Fin Δ, s₂.1 = p.1.1 ∧ (σ' s₂).1 = (σ' p.2).1

/-- **Inverse count**: at most `n Δ³` pairs `(s, t)` lie in the inverse set. -/
theorem card_inverse_le (σ' : Cfg n Δ) : #{p | InvSet σ' p} ≤ n * Δ * Δ * Δ := by
  have hsub : (univ.filter fun p => InvSet σ' p) ⊆
      (univ : Finset ((Fin n × Fin Δ) × Fin Δ × Fin Δ)).image
        (fun x => (x.1, σ'.symm ((σ' (x.1.1, x.2.1)).1, x.2.2))) := by
    rintro ⟨s, t⟩ hp
    obtain ⟨s₂, h1, h2⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_image.2 ⟨(s, s₂.2, (σ' t).2), mem_univ _, ?_⟩
    have hs₂ : ((s.1, s₂.2) : Fin n × Fin Δ) = s₂ := by rw [← h1]
    simp only [hs₂, h2, Prod.mk.eta, Equiv.symm_apply_apply]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- Duplicated stub: some other stub at the same left vertex is matched into the same right
vertex. -/
def Dup (σ : Cfg n Δ) (s : Fin n × Fin Δ) : Prop :=
  ∃ s₂ : Fin n × Fin Δ, s₂.1 = s.1 ∧ s₂ ≠ s ∧ (σ s₂).1 = (σ s).1

theorem exists_dup {σ : Cfg n Δ} (h : 1 ≤ ppCount σ) : ∃ s, Dup σ s := by
  unfold ppCount at h
  obtain ⟨⟨v, k, k'⟩, hp⟩ := Finset.card_pos.1 h
  obtain ⟨hlt, heq⟩ := (Finset.mem_filter.1 hp).2
  exact ⟨(v, k), (v, k'), rfl, fun h => (ne_of_lt hlt) (Prod.mk.inj h).2.symm, heq.symm⟩

/-- Mass of the configurations with fewer than `j` parallel pairs, as a sum over levels. -/
theorem sum_range_levels (W : Cfg n Δ → ℝ) (j : ℕ) :
    ∑ k ∈ range j, ∑ σ, (if ppCount σ = k then W σ else 0) =
      ∑ σ, if ppCount σ < j then W σ else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem sum_slice_le {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ)
    (hg : ∀ p, 0 ≤ g p) (a : α) : ∑ b, g (a, b) ≤ ∑ p, g p := by
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a => ∑ b, g (a, b))
    (fun a _ => Finset.sum_nonneg fun b _ => hg (a, b)) (mem_univ a)

/-- The forward switching term: `σ` has `j` parallel pairs, `p.1` is duplicated and `p.2` is
a valid partner. -/
def fwdTerm {χ : Type*} (X : Fin n → χ) (W : Cfg n Δ → ℝ) (j : ℕ) (σ : Cfg n Δ)
    (p : (Fin n × Fin Δ) × (Fin n × Fin Δ)) : ℝ :=
  if ppCount σ = j ∧ Dup σ p.1 ∧ Valid X σ p.1 p.2 then W σ else 0

theorem fwdTerm_nonneg {χ : Type*} (X : Fin n → χ) {W : Cfg n Δ → ℝ} (hW : ∀ σ, 0 ≤ W σ)
    (j : ℕ) (σ : Cfg n Δ) (p : (Fin n × Fin Δ) × (Fin n × Fin Δ)) : 0 ≤ fwdTerm X W j σ p := by
  unfold fwdTerm; split_ifs <;> simp [hW σ]

theorem fwd_lower {χ : Type*} {ξ : ℝ} (X : Fin n → χ) {W : Cfg n Δ → ℝ} (hW : ∀ σ, 0 ≤ W σ)
    (hX : ∀ v, ξ * n ≤ (#{v' | X v' = X v} : ℝ)) {j : ℕ} (hj : 1 ≤ j) (σ : Cfg n Δ)
    (hσ : ppCount σ = j) :
    ((Δ : ℝ) * (ξ * n) - 2 * (Δ : ℝ) ^ 2) * W σ ≤ ∑ p, fwdTerm X W j σ p := by
  obtain ⟨s₀, hs₀⟩ := exists_dup (σ := σ) (hσ ▸ hj)
  calc ((Δ : ℝ) * (ξ * n) - 2 * (Δ : ℝ) ^ 2) * W σ ≤ (#{t | Valid X σ s₀ t} : ℝ) * W σ :=
        mul_le_mul_of_nonneg_right (card_valid_ge σ X hX s₀) (hW σ)
    _ = ∑ t, (if Valid X σ s₀ t then W σ else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ t, fwdTerm X W j σ (s₀, t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold fwdTerm
        simp only [hσ, hs₀, true_and]
    _ ≤ ∑ p, fwdTerm X W j σ p := sum_slice_le _ (fwdTerm_nonneg X hW j σ) s₀

theorem fwd_upper {χ χ' : Type*} (X : Fin n → χ) (Y : Fin n → χ') {W : Cfg n Δ → ℝ}
    (hW : ColourInv X Y W) (j : ℕ) (p : (Fin n × Fin Δ) × (Fin n × Fin Δ)) :
    ∑ σ, fwdTerm X W j σ p ≤ ∑ σ', (if ppCount σ' < j ∧ InvSet σ' p then W σ' else 0) := by
  obtain ⟨s, t⟩ := p
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap s t))]
  refine Finset.sum_le_sum fun σ' _ => ?_
  simp only [Equiv.coe_mulRight]
  unfold fwdTerm
  by_cases hcond : ppCount (σ' * Equiv.swap s t) = j ∧ Dup (σ' * Equiv.swap s t) s ∧
      Valid X (σ' * Equiv.swap s t) s t
  · rw [if_pos hcond]
    obtain ⟨hpp, ⟨s₂, hs₂1, hs₂ne, hs₂eq⟩, hXts, hnt, hns⟩ := hcond
    have hσ' : (Equiv.swap s t).trans (σ' * Equiv.swap s t) = σ' := by
      show (σ' * Equiv.swap s t) * Equiv.swap s t = σ'
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have hst1 : s.1 ≠ t.1 := by
      intro h
      apply hnt s₂.2
      rw [← h, show ((s.1, s₂.2) : Fin n × Fin Δ) = s₂ by rw [← hs₂1], hs₂eq]
    have hlt : ppCount σ' < j := by
      rw [← hσ', ← hpp]; exact ppCount_swap_lt _ hs₂1 hs₂ne hs₂eq hnt hns
    have hinv : InvSet σ' (s, t) := by
      refine ⟨s₂, hs₂1, ?_⟩
      have hs₂t : s₂ ≠ t := fun h => hst1 (by rw [← hs₂1, h])
      have e1 : σ' s₂ = (σ' * Equiv.swap s t) s₂ := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hs₂ne hs₂t]
      have e2 : σ' t = (σ' * Equiv.swap s t) s := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      rw [e1, e2]; exact hs₂eq
    rw [if_pos ⟨hlt, hinv⟩]
    have h1 := hW.swap σ' s t hXts.symm
    have h2 : (Equiv.swap s t).trans σ' = σ' * Equiv.swap s t := rfl
    rw [← h2, h1]
  · rw [if_neg hcond]
    split_ifs <;> simp [hW.nonneg σ']

/-- **Switching step** (PORTS §5): `U_j ≤ (2Δ²/ξ) Σ_{k<j} U_k` for large `n`. -/
theorem switching_step {χ χ' : Type*} {ξ : ℝ} (hξ : 0 < ξ) (Δ : ℕ) (hΔ : 0 < Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → χ) (Y : Fin n → χ') (W : Cfg n Δ → ℝ),
      VGood ξ X Y → ColourInv X Y W → ∀ j, 1 ≤ j →
      ∑ σ, (if ppCount σ = j then W σ else 0) ≤
        (2 * (Δ : ℝ) ^ 2 / ξ) * ∑ k ∈ range j, ∑ σ, (if ppCount σ = k then W σ else 0) := by
  filter_upwards [eventually_ge_atTop ⌈4 * (Δ : ℝ) / ξ⌉₊, eventually_gt_atTop 0] with n hn hn0
  intro X Y W hg hW j hj
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn4 : 4 * (Δ : ℝ) / ξ ≤ n := (Nat.ceil_le).1 hn
  have hn4' : 4 * (Δ : ℝ) ≤ ξ * n := by
    rw [div_le_iff₀ hξ] at hn4; linarith
  have hc : (Δ : ℝ) * (ξ * n) / 2 ≤ (Δ : ℝ) * (ξ * n) - 2 * (Δ : ℝ) ^ 2 := by nlinarith
  rw [sum_range_levels]
  set S := ∑ σ, (if ppCount σ < j then W σ else 0) with hSdef
  set Uj := ∑ σ, (if ppCount σ = j then W σ else 0) with hUjdef
  set Fwd := ∑ σ : Cfg n Δ, ∑ p, fwdTerm X W j σ p with hFwd
  have hlow : ((Δ : ℝ) * (ξ * n) - 2 * (Δ : ℝ) ^ 2) * Uj ≤ Fwd := by
    rw [hUjdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hσ : ppCount σ = j
    · rw [if_pos hσ]; exact fwd_lower X hW.nonneg hg.1 hj σ hσ
    · rw [if_neg hσ, mul_zero]
      exact Finset.sum_nonneg fun p _ => fwdTerm_nonneg X hW.nonneg j σ p
  have hup : Fwd ≤ (n * Δ * Δ * Δ : ℝ) * S := by
    rw [hFwd, Finset.sum_comm]
    refine (Finset.sum_le_sum fun p _ => fwd_upper X Y hW j p).trans
      (le_of_eq_of_le (Finset.sum_comm) ?_)
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ' _ => ?_
    by_cases hlt : ppCount σ' < j
    · simp only [hlt, true_and, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc' : ((#{p | InvSet σ' p} : ℕ) : ℝ) ≤ (n * Δ * Δ * Δ : ℕ) := by
        exact_mod_cast card_inverse_le σ'
      push_cast at hc'
      exact mul_le_mul_of_nonneg_right hc' (hW.nonneg σ')
    · simp [hlt]
  have hUj0 : 0 ≤ Uj := Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [hW.nonneg σ]
  have hkey : (Δ : ℝ) * (ξ * n) / 2 * Uj ≤ (n * Δ * Δ * Δ : ℝ) * S :=
    (mul_le_mul_of_nonneg_right hc hUj0).trans (hlow.trans hup)
  have hpos : (0 : ℝ) < (Δ : ℝ) * (ξ * n) / 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hpos]
  calc (Δ : ℝ) * (ξ * n) / 2 * Uj ≤ (n * Δ * Δ * Δ : ℝ) * S := hkey
    _ = (Δ : ℝ) * (ξ * n) / 2 * (2 * (Δ : ℝ) ^ 2 / ξ * S) := by
        field_simp

end

end Potts.Hardness.Ports.AsymSimple
