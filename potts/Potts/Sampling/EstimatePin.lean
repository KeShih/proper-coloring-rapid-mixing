import Potts.Model.Weight
import Potts.Sampling.EstimateTape
import Potts.Sampling.EstimatePotts
import SpareOne.Product

/-! # Blank-pin telescoping

Fix an ordering `ord : Fin n ≃ V` of the sites. The residual instance `k`
pins the sites `ord 0, …, ord (k-1)` to their private blanks, inside the same
vertex type and graph: their public lists become empty and their blank
probability becomes one; every other site keeps its list and `lam`.

With `Zres k = ∑ₓ weight⁽ᵏ⁾ x`, the conditional blank probability of the
site `ord k` under the law `∝ weight⁽ᵏ⁾` is `pinProb k = lam (ord k) Zres (k+1) / Zres k`
(`pinProb_eq`), `Zres 0` is the partition function of the original instance
and `Zres n = 1`. Hence `Z = (∏ lam (ord k)) / ∏ pinProb k`
(`partZ_eq_div`); for a common `λ` this is `λⁿ / ∏ pinProb k`. Each factor is at
least `lam/(lam + Q)` when public lists have at most `Q` labels and edge
factors lie in `[0,1]` (`pinProb_ge`, conditioning on all other sites).

Pinning keeps the graph, so the effective spare of an unpinned site is
unchanged, and pinned sites are not `Movable`; the spare condition of the gap
theorem therefore passes to every residual instance (`spare_condition_pin`,
`spare_condition_pin_unit`). The other standing hypotheses pass as well
(`pinList_subset`, `pinList_card_le`, `pinLam_bounds`, `le_pinLam`), and the
all-blank state has normalized mass at least `p₀^(n-k)` in the residual
instance `k` (`blank_mass_ge`, the warm start of the chain).

The identities are proved for the closed form `potts` in
`Potts.Sampling.EstimatePotts` and transferred to `weight` through
`weight_eq_potts`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

section Model

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

/-- Partition function `∑ₓ weight x` of an instance (blank activity `lam`). -/
def partZ : ℝ := ∑ x ∈ states A p, weight G β lam A p x

/-- Conditional probability that `v` carries its blank, under the law `∝ weight`. -/
def blankProb (v : V) : ℝ :=
  normProb (states A p) (weight G β lam A p) fun x => x v = blank p v

/-- Partition function of the residual instance `k`. -/
def Zres (ord : Fin n ≃ V) (k : ℕ) : ℝ :=
  partZ G β (pinLam lam ord k) (pinList A ord k) p

/-- The `k`-th telescoping factor: blank probability of `ord k` in the residual instance `k`. -/
def pinProb (ord : Fin n ≃ V) (k : Fin n) : ℝ :=
  blankProb G β (pinLam lam ord k) (pinList A ord k) p (ord k)

variable {G β lam A p} (ord : Fin n ≃ V)

theorem pinList_zero : pinList A ord 0 = A := by
  funext v; simp [pinList]

theorem pinLam_zero : pinLam lam ord 0 = lam := by
  funext v; simp [pinLam]

theorem Zres_zero : Zres G β lam A p ord 0 = partZ G β lam A p := by
  simp [Zres, pinList_zero, pinLam_zero]

/-- All sites pinned: only the all-blank state remains, of weight one. -/
theorem Zres_last (hA : ∀ v, A v ⊆ range p) : Zres G β lam A p ord n = 1 := by
  unfold Zres partZ
  rw [states_pin_last, sum_singleton, weight_eq_potts _ _ _ _ _ (pinList_subset ord hA n),
    potts_blank]
  exact prod_eq_one fun v _ => pinLam_last ord lam v

theorem Zres_pos (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) (k : ℕ) : 0 < Zres G β lam A p ord k := by
  unfold Zres partZ
  have hA' := pinList_subset ord hA k
  have hnn : ∀ x ∈ states (pinList A ord k) p,
      0 ≤ weight G β (pinLam lam ord k) (pinList A ord k) p x := fun x _ => by
    rw [weight_eq_potts _ _ _ _ _ hA']
    exact potts_nonneg G β _ hβ (fun v => (pinLam_pos ord lam hlam k v).le) x
  refine lt_of_lt_of_le ?_ (single_le_sum hnn blank_mem_states)
  rw [weight_eq_potts _ _ _ _ _ hA', potts_blank]
  exact prod_pos fun v _ => pinLam_pos ord lam hlam k v

/-- The blank mass of `ord k` in the residual instance `k` is `lam (ord k) Zres (k+1)`. -/
theorem sum_blank_pin (hA : ∀ v, A v ⊆ range p) (k : Fin n) :
    ∑ x ∈ states (pinList A ord k) p,
      (if x (ord k) = blank p (ord k) then
        weight G β (pinLam lam ord k) (pinList A ord k) p x else 0) =
      lam (ord k) * Zres G β lam A p ord (k + 1) := by
  rw [← sum_filter, states_pin_succ, Zres, partZ, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [weight_eq_potts _ _ _ _ _ (pinList_subset ord hA _),
    weight_eq_potts _ _ _ _ _ (pinList_subset ord hA _), potts_pin_succ ord G β lam k hx]

theorem pinProb_eq_sum (k : Fin n) :
    pinProb G β lam A p ord k =
      (∑ x ∈ states (pinList A ord k) p,
        (if x (ord k) = blank p (ord k) then
          weight G β (pinLam lam ord k) (pinList A ord k) p x else 0)) /
        Zres G β lam A p ord k := by
  unfold pinProb blankProb normProb Zres partZ
  congr 1
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

/-- The blank probability of `ord k` in the residual instance `k`. -/
theorem pinProb_eq (hA : ∀ v, A v ⊆ range p) (k : Fin n) :
    pinProb G β lam A p ord k =
      lam (ord k) * Zres G β lam A p ord (k + 1) / Zres G β lam A p ord k := by
  rw [pinProb_eq_sum, sum_blank_pin ord hA]

theorem pinProb_pos (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) (k : Fin n) : 0 < pinProb G β lam A p ord k := by
  rw [pinProb_eq ord hA]
  exact div_pos (mul_pos (hlam _) (Zres_pos ord hA hβ hlam _)) (Zres_pos ord hA hβ hlam _)

/-- Telescoping: `Z · ∏ pinProb k = ∏ lam (ord k)`. -/
theorem partZ_mul_prod (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) :
    partZ G β lam A p * ∏ k, pinProb G β lam A p ord k = ∏ k, lam (ord k) := by
  have hpos := Zres_pos ord hA hβ hlam
  have h := SpareOne.product_ratios n (Zres G β lam A p ord) (fun j _ => hpos j)
  rw [Zres_last ord hA, Zres_zero] at h
  have hprod : ∏ k, pinProb G β lam A p ord k =
      (∏ k, lam (ord k)) * ∏ k : Fin n, Zres G β lam A p ord (k.val + 1) /
        Zres G β lam A p ord k.val := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by rw [pinProb_eq ord hA]; ring
  rw [hprod, mul_left_comm, h, mul_one]

theorem partZ_eq_div (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) :
    partZ G β lam A p = (∏ k, lam (ord k)) / ∏ k, pinProb G β lam A p ord k := by
  rw [← partZ_mul_prod ord hA hβ hlam, mul_div_cancel_right₀]
  exact (prod_pos fun k _ => pinProb_pos ord hA hβ hlam k).ne'

/-- Common blank activity: `Z_λ = λⁿ / ∏ pinProb k`. -/
theorem partZ_const (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    {l : ℝ} (hl : 0 < l) :
    partZ G β (fun _ => l) A p = l ^ n / ∏ k, pinProb G β (fun _ => l) A p ord k := by
  rw [partZ_eq_div ord hA hβ (fun _ => hl), prod_const, card_univ, Fintype.card_fin]

/-- Lower bound on each factor, conditioning on all other sites. -/
theorem pinProb_ge (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) (k : Fin n) :
    lam (ord k) / (lam (ord k) + Q) ≤ pinProb G β lam A p ord k := by
  have hA' := pinList_subset ord hA k
  have hlam' : ∀ u, 0 ≤ pinLam lam ord k u := fun u => (pinLam_pos ord lam hlam k u).le
  have hw : ∀ x, weight G β (pinLam lam ord k) (pinList A ord k) p x =
      potts G β (pinLam lam ord k) (pinList A ord k) p x := weight_eq_potts _ _ _ _ _ hA'
  have hlow := potts_blank_lower G β (pinLam lam ord k) hA' hβ hlam' (ord k)
  have hLv : pinLam lam ord k (ord k) = lam (ord k) := by simp [pinLam]
  have hAv : pinList A ord k (ord k) = A (ord k) := by simp [pinList]
  rw [hLv, hAv] at hlow
  set Nb := ∑ x ∈ states (pinList A ord k) p, (if x (ord k) = blank p (ord k) then
    potts G β (pinLam lam ord k) (pinList A ord k) p x else 0)
  set Nn := ∑ x ∈ states (pinList A ord k) p, (if x (ord k) = blank p (ord k) then 0 else
    potts G β (pinLam lam ord k) (pinList A ord k) p x)
  have hNb : Nb = lam (ord k) * Zres G β lam A p ord (k + 1) := by
    rw [← sum_blank_pin ord hA k]
    exact sum_congr rfl fun x _ => by rw [hw]
  have hZ : Zres G β lam A p ord k = Nb + Nn := by
    unfold Zres partZ
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hw]; split <;> ring
  have hβ0 : ∀ e ∈ G.edgeFinset, 0 ≤ β e := fun e he => (hβ e he).1
  have hNbpos : 0 < Nb := by
    rw [hNb]; exact mul_pos (hlam _) (Zres_pos ord hA hβ0 hlam _)
  have hNn : 0 ≤ Nn := sum_nonneg fun x _ => by
    split
    · exact le_rfl
    · exact potts_nonneg G β _ hβ0 hlam' x
  have hpin : pinProb G β lam A p ord k = Nb / (Nb + Nn) := by
    rw [pinProb_eq_sum, ← hZ]
    congr 1
    exact sum_congr rfl fun x _ => by rw [hw]
  rw [hpin, div_le_div_iff₀ (by have := hlam (ord k); positivity) (by linarith)]
  have hQ' : ((A (ord k)).card : ℝ) ≤ Q := by exact_mod_cast hQ (ord k)
  nlinarith [mul_le_mul_of_nonneg_right hQ' hNbpos.le]

/-- One telescoping step for the normalized all-blank mass. -/
theorem blank_mass_succ (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) (k : Fin n) :
    weight G β (pinLam lam ord k) (pinList A ord k) p (fun v => blank p v) /
        Zres G β lam A p ord k =
      pinProb G β lam A p ord k *
        (weight G β (pinLam lam ord (k + 1)) (pinList A ord (k + 1)) p (fun v => blank p v) /
          Zres G β lam A p ord (k + 1)) := by
  have h1 := Zres_pos ord hA hβ hlam (k + 1)
  rw [weight_eq_potts _ _ _ _ _ (pinList_subset ord hA _),
    weight_eq_potts _ _ _ _ _ (pinList_subset ord hA _),
    potts_pin_succ ord G β lam k blank_mem_states, pinProb_eq ord hA]
  field_simp

/-- **Warm start.** If every telescoping factor is at least `p₀`, the
all-blank state has normalized mass at least `p₀^(n-k)` in the residual
instance `k`; with `pinProb_ge` this gives `(λ/(λ+Q))ⁿ` for a common `λ`. -/
theorem blank_mass_ge (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (hlam : ∀ v, 0 < lam v) {p₀ : ℝ} (hp : 0 ≤ p₀)
    (hP : ∀ j, p₀ ≤ pinProb G β lam A p ord j) {k : ℕ} (hk : k ≤ n) :
    p₀ ^ (n - k) ≤ weight G β (pinLam lam ord k) (pinList A ord k) p (fun v => blank p v) /
      Zres G β lam A p ord k := by
  suffices h : ∀ m k, k + m = n → p₀ ^ m ≤
      weight G β (pinLam lam ord k) (pinList A ord k) p (fun v => blank p v) /
        Zres G β lam A p ord k from h (n - k) k (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = n := by omega
    rw [Zres_last ord hA, weight_eq_potts _ _ _ _ _ (pinList_subset ord hA _), potts_blank,
      prod_eq_one fun v _ => pinLam_last ord lam v]
    simp
  | succ m ih =>
    intro k hk
    have hkn : k < n := by omega
    have h := blank_mass_succ ord hA hβ hlam ⟨k, hkn⟩
    simp only at h
    rw [h, pow_succ']
    exact mul_le_mul (hP _) (ih (k + 1) (by omega)) (pow_nonneg hp _)
      ((hp.trans (hP _)))

end Model

section Spare

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) {lam : V → ℝ}
  {A : V → Finset ℕ} (ord : Fin n ≃ V) {k : ℕ}

/-- Pinning does not change the effective spare of an unpinned site. -/
theorem effSpare_pin {i : V} (hi : k ≤ (ord.symm i).val) :
    effSpare G β (pinList A ord k) i = effSpare G β A i := by
  simp [effSpare, pinList, not_lt.mpr hi]

/-- Pinned sites are permanent pins. -/
theorem not_movable_pin {i : V} (hi : (ord.symm i).val < k) :
    ¬ Movable (pinList A ord k) (pinLam lam ord k) i := by
  simp [Movable, pinList, pinLam, hi]

theorem movable_pin_iff {i : V} (hi : k ≤ (ord.symm i).val) :
    Movable (pinList A ord k) (pinLam lam ord k) i ↔ Movable A lam i := by
  simp [Movable, pinList, pinLam, not_lt.mpr hi]

/-- The spare condition of `averaged_gap` passes to every residual instance. -/
theorem spare_condition_pin {w : V → ℝ} {a : ℝ}
    (hs : ∀ i, Movable A lam i → a * w i ≤ effSpare G β A i + lam i) :
    ∀ i, Movable (pinList A ord k) (pinLam lam ord k) i →
      a * w i ≤ effSpare G β (pinList A ord k) i + pinLam lam ord k i := by
  intro i hi
  by_cases h : (ord.symm i).val < k
  · exact absurd hi (not_movable_pin ord h)
  · have h' := not_lt.mp h
    rw [effSpare_pin G β ord h', show pinLam lam ord k i = lam i by simp [pinLam, h]]
    exact hs i ((movable_pin_iff ord h').mp hi)

/-- Unit-mass form of `spare_condition_pin`. -/
theorem spare_condition_pin_unit {a : ℝ}
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i) :
    ∀ i, Movable (pinList A ord k) (pinLam lam ord k) i →
      a ≤ effSpare G β (pinList A ord k) i + pinLam lam ord k i := by
  intro i hi
  simpa using spare_condition_pin G β ord (w := fun _ => 1) (a := a)
    (fun i h => by simpa using hs i h) i hi

end Spare

section Residual

/-! ### The residual instances satisfy the hypotheses of the sampler

These adapters transfer the standing hypotheses of the original instance
(lists in `range p` of size at most `Q`, `0 < lam ≤ 1`, `lam ≥ l₀`) to every
residual instance, for use with the chain workstream's sampler theorems. -/

variable {lam : V → ℝ} {A : V → Finset ℕ} (ord : Fin n ≃ V) (k : ℕ)

theorem pinList_card_le {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) (v : V) :
    (pinList A ord k v).card ≤ Q := by
  unfold pinList; split
  · simp
  · exact hQ v

theorem pinLam_bounds (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) (v : V) :
    0 < pinLam lam ord k v ∧ pinLam lam ord k v ≤ 1 := by
  unfold pinLam; split
  · exact ⟨one_pos, le_rfl⟩
  · exact hlam v

theorem le_pinLam {l₀ : ℝ} (hl₀ : l₀ ≤ 1) (hl : ∀ v, l₀ ≤ lam v) (v : V) :
    l₀ ≤ pinLam lam ord k v := by
  unfold pinLam; split
  · exact hl₀
  · exact hl v

end Residual

end

end Potts
