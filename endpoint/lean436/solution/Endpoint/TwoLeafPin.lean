import Endpoint.TwoLeafActions
import Endpoint.TwoLeafPinRows
import Endpoint.TwoLeafPinAction

/-! # Charging the two-color leaf discrepancy to the neighbor's winning modes -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T p : Finset ℕ} {e : V → Option ℕ}
  {i v : V} {c γ : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Q" => B G (pinList L i γ) s σ
local notation "Z" => {x // x ∈ pinned G (pinList L i γ) s σ}

omit [Fintype V] in
private theorem keep_factor (w : V → ℝ) {A : Finset (Finset V)} (ha : A.Nonempty)
    (hi : i ∉ chooseMin w A) : factor w (keep i A) = factor w A := by
  have hm : chooseMin w A ∈ keep i A := mem_filter.mpr ⟨(choose_spec w ha).1,hi⟩
  obtain ⟨hb,hb'⟩ := choose_spec w (show (keep i A).Nonempty from ⟨_,hm⟩)
  exact congrArg Inv.inv (le_antisymm (hb' _ hm) ((choose_spec w ha).2 _ (mem_filter.mp hb).1))

private theorem keep_le (w : V → ℝ) (hw : ∀ j ∈ s, 0 < w j) (k : M) (i : V) :
    0 ≤ factor w (keep i (Walsh.trees W k)) ∧
      factor w (keep i (Walsh.trees W k)) ≤ factor w (Walsh.trees W k) := by
  have hpos (d) (hd : d ∈ Walsh.trees W k) : 0 < ∑ j ∈ d, w j :=
    sum_pos (fun j hj => hw j ((active_mark hd).1 hj)) (active_mark hd).ne
  obtain ⟨hm,hmin⟩ := choose_spec w (Walsh.trees_nonempty W k)
  rcases (keep i (Walsh.trees W k)).eq_empty_or_nonempty with he | he
  · rw [he, show factor w ∅ = 0 by simp [factor,chooseMin]]
    exact ⟨le_rfl, (inv_pos.mpr (hpos _ hm)).le⟩
  obtain ⟨hd,_⟩ := choose_spec w he
  have hd' := (mem_filter.mp hd).1
  exact ⟨(inv_pos.mpr (hpos _ hd')).le, inv_anti₀ (hpos _ hm) (hmin _ hd')⟩

private def selectedRows (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
    (i : V) (p : Finset ℕ) (w : V → ℝ) :=
  (modes G L s σ T e).filter fun k =>
    pair k = p ∧ i ∈ chooseMin w (Walsh.trees (B G L s σ) k)

private def discrepancy (w : V → ℝ) (i : V) (f : S → ℝ) (k : M) : ℝ :=
  coeff (Walsh.rows W) f k *
    (factor w (keep i (Walsh.trees W k)) - factor w (Walsh.trees W k))

private def expansion (T : Finset ℕ) (e : V → Option ℕ) (w : V → ℝ) (i : V)
    (p : Finset ℕ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ k ∈ selectedRows G L s σ T e i p w, Walsh.rows W k x * discrepancy w i f k

private theorem pin_expansion (hp : p ∈ T.powersetCard 2) (w : V → ℝ)
    (f : S → ℝ) (g : Z → ℝ)
    (hf : ∀ x : S, ∀ y : Z, extKey s T x.val = e ∧ x.val = y.val → f x = g y)
    {x : S} {y : Z} (hxy : extKey s T x.val = e ∧ x.val = y.val) :
    action G (pinList L i γ) s σ (mass G (pinList L i γ) s σ w) g p y -
      action G L s σ (mass G L s σ w) f p x = expansion T e w i p f x := by
  rw [pin_action hp w f g hf hxy]
  have he : action G L s σ (mass G L s σ w) f p x =
      mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W) (factor w) f x := by
    unfold mix pairRows action slow
    exact sum_congr rfl fun k _ => by rw [tree_factor, div_eq_mul_inv]
  rw [he]
  unfold mix
  rw [← sum_sub_distrib]
  trans ∑ k ∈ pairRows G L s σ p, Walsh.rows W k x * discrepancy w i f k
  · exact sum_congr rfl fun k _ => by simp only [discrepancy,mul_sub]
  symm
  refine sum_subset (fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.1⟩) ?_
  intro k hk hnot
  by_cases hz : Walsh.rows W k x = 0
  · rw [hz, zero_mul]
  have hpair := (mem_filter.mp hk).2
  have hT : pair k ⊆ T := hpair.symm ▸ (mem_powersetCard.mp hp).1
  have hM : k ∈ modes G L s σ T e := mem_modes.mpr
    ⟨hT, (row_key hT hz).symm.trans hxy.1⟩
  have hi : i ∉ chooseMin w (Walsh.trees W k) :=
    fun hi => hnot (mem_filter.mpr ⟨hM,hpair,hi⟩)
  simp [discrepancy, keep_factor w (Walsh.trees_nonempty W k) hi]

private theorem expansion_bound (hγ : γ ∈ p) (w : V → ℝ) (hw : ∀ j ∈ s, 0 < w j)
    (f : S → ℝ) :
    2 * (∑ x : S with x.val i = γ, (expansion T e w i p f x)^2) ≤
      assigned G L s σ T e i p w f := by
  unfold expansion
  rw [pin_norm _ _ hγ (fun k hk => (mem_filter.mp hk).2.1)
    (fun k hk => ⟨_, (choose_spec w (Walsh.trees_nonempty W k)).1, (mem_filter.mp hk).2.2⟩)]
  refine sum_le_sum fun k _ => ?_
  obtain ⟨hlo,hhi⟩ := keep_le w hw k i
  unfold discrepancy slow
  have he (a b : ℝ) : (a - b)^2 = (b - a)^2 := by ring
  rw [div_eq_mul_inv, ← tree_factor, mul_pow, mul_pow, he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr hhi) (sub_le_self _ hlo) 2) (sq_nonneg _)

local notation "H" => G.deleteIncidenceSet v
local notation "s₀" => (s.erase v)
local notation "σ₀" => (Function.update σ v c)
local notation "e₀" => (Function.update e v (some c))
local notation "Y" => {y // y ∈ child G L s σ T e v c}
local notation "Y'" => {y // y ∈ child G (pinList L i γ) s σ T e v c}

/-- On the two-extension states the squared change in the pair current,
counted twice, is at most the unpinned current assigned to the neighbor. -/
theorem delta_bound (hp : p ∈ T.powersetCard 2) (hγ : γ ∈ p) (w : V → ℝ)
    (hw : ∀ j, j ≠ v → 0 < w j)
    (f : ↥(pinned H L s₀ σ₀) → ℝ) (g : ↥(pinned H (pinList L i γ) s₀ σ₀) → ℝ)
    (hfg : ∀ y : Y', f (pinEquiv G L s σ T e v c i γ y).val.val = g y.val) :
    2 * (∑ y ∈ doubles G L s σ T e v c i γ, (delta G L s σ T e v c i γ w f g p y)^2) ≤
      assigned H L s₀ σ₀ T e₀ i p w f := by
  have he : ∀ x : ↥(pinned H L s₀ σ₀), ∀ y : ↥(pinned H (pinList L i γ) s₀ σ₀),
      extKey s₀ T x.val = e₀ ∧ x.val = y.val → f x = g y := by
    intro x y h
    let z : Y' := ⟨y,mem_sector.mpr (by rw [← h.2]; exact h.1)⟩
    have hz : (pinEquiv G L s σ T e v c i γ z).val.val = x := Subtype.ext h.2.symm
    exact (congrArg f hz).symm.trans (hfg z)
  refine le_trans ?_ (expansion_bound (T := T) (e := e₀) (i := i) hγ w
    (fun j hj => hw j (mem_erase.mp hj).1) f)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let U := doubles G L s σ T e v c i γ
  trans ∑ x ∈ U.image (fun y : Y => y.val), (expansion T e₀ w i p f x)^2
  · apply le_of_eq
    rw [sum_image (show Function.Injective (fun y : Y => y.val) from Subtype.val_injective).injOn]
    refine sum_congr rfl fun y hy => ?_
    rw [delta, dif_pos hy]
    exact congrArg (· ^ 2) (pin_expansion hp w f g he
      (x := y.val) (y := ((pinEquiv G L s σ T e v c i γ).symm ⟨y,hy⟩).val)
      ⟨mem_sector.mp y.property,rfl⟩)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_doubles ..).mp hy⟩

end

end Endpoint.Palette.TwoLeaf
