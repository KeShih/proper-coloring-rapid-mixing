import Endpoint.MultiTwoLeafDef
import Endpoint.MultiTwoLeafMix
import Endpoint.MultiTwoLeafSum
import Endpoint.MultiLeafCost
import Endpoint.TwoLeafChargeSum

/-! # Cost transfer for a multigraph leaf with two available colors -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open Endpoint.Palette.TwoLeaf (pinList net)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M : Multi V} {L : V → Finset ℕ} {v : V} {T p : Finset ℕ} {α β γ : ℕ}

local notation "X" => {s // s ∈ Ω M.support L}

private theorem charge_sum (σ : V → ℕ) (i : V) (γ : ℕ) (p : Finset ℕ)
    (w : V → ℝ) (f : X → ℝ) :
    (∑ s, mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
      (net i γ p w (M.spare L)) f s * f s) =
    (∑ s, mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
      (clean w (M.spare L)) f s * f s) -
      if γ ∈ p then M.assigned L σ i p w f else 0 := by
  by_cases h : γ ∈ p
  · rw [if_pos h, assigned, sum_filter]
    unfold mix
    simp only [sum_mul]
    rw [sum_comm (s := univ),sum_comm (s := univ),← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [mul_right_comm (M.rows L σ k _), ← sum_mul]
    rw [net, clean, multi_factor]
    simp only [slow, coeff, div_eq_mul_inv]
    by_cases hi : i ∈ chooseMin w (M.trees L σ k) <;> simp [h,hi]
    ring
  · simp [net,h,clean,mix]

private theorem cost_net_le (σ : V → ℕ) (hL : ∀ i, L i ⊆ T)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (i : V) (w : V → ℝ) (f : X → ℝ) :
    (∑ p ∈ T.powersetCard 2, ∑ s, mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
      (net i γ p w (M.spare L)) f s * f s) ≤
    cost (fun k => ∑ j ∈ chooseMin w (M.trees L σ k), M.spare L j)
      (slow (M.rows L σ) (M.weight L σ w) f) -
      (M.assigned L σ i {α,γ} w f + M.assigned L σ i {β,γ} w f) := by
  simp_rw [charge_sum]
  rw [sum_sub_distrib,← cost_clean M L σ hL]
  apply sub_le_sub_left
  let A : Finset (Finset ℕ) := {{α,γ},{β,γ}}
  have hsub : A ⊆ T.powersetCard 2 := by
    intro q hq
    simp only [A,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> rw [mem_powersetCard,hT] <;> simp [hb,hg]
  have hne : ({α,γ} : Finset ℕ) ≠ {β,γ} := by
    intro h
    have hx : α ∈ ({β,γ} : Finset ℕ) := by rw [← h]; simp
    simp [ha,hb] at hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · simp [A,hne]
  · intro q _ _
    split
    · exact sum_nonneg fun k _ => sq_nonneg _
    · exact le_refl _

local notation "Y" => {j : V // j ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (L ∘ Subtype.val)
local notation "U" => {u // u ∈ Ω (support N) J}

variable {x : {j : V // j ≠ v}}

private theorem one_spare (hn : M.OneNeighbor v x) (d : Finset Y) :
    (∑ i ∈ includeSet v d, M.spare L i) =
      (∑ i ∈ d, (N).spare J i) - (if x ∈ d then (1 : ℝ) else 0) := by
  rw [spare_includeSet]
  simp [deg,show ∀ i, M.mult v i = if i = x.val then 1 else 0 from hn]
  rfl

private theorem leaf_spare (hn : M.OneNeighbor v x) (hl : L v = {α,β}) (ha : α ≠ β)
    (d : Finset Y) :
    (∑ i ∈ leafSet v x d, M.spare L i) = ∑ i ∈ d, (N).spare J i := by
  have hv : M.spare L v = 1 := by norm_num [spare,hn.degree,hl,ha]
  rw [leafSet]
  split
  · rename_i hx
    rw [sum_insert (notMem_includeSet _ _), one_spare hn, hv, if_pos hx]
    ring
  · rename_i hx
    rw [one_spare hn, if_neg hx, sub_zero]

local notation "K" => (pinList J x γ)
local notation "U'" => {u // u ∈ Ω (support N) K}

private theorem spare_pin (hn : M.OneNeighbor v x) (d : Finset Y) (hx : x ∉ d) :
    (∑ i ∈ includeSet v d, M.spare L i) = ∑ i ∈ d, (N).spare K i := by
  rw [one_spare hn,if_neg hx,sub_zero]
  refine sum_congr rfl fun j hj => ?_
  have hne : j ≠ x := fun h => hx (h ▸ hj)
  simp [spare,pinList,hne]

private theorem charge_at (σ : V → ℕ) (i : V) (k : M.Mode L σ) (s : X)
    (hk : pair k = p) (hz : M.rows L σ k s ≠ 0)
    (hc : γ ∈ p ∨ s.val i ∉ p) {d : Finset V} (hd : d ∈ M.trees L σ k) :
    (γ ∈ p ∧ i ∈ d) ↔ i ∈ d := by
  refine ⟨And.right,fun h => ⟨hc.resolve_right ?_,h⟩⟩
  intro hne
  apply hne
  rw [← hk]
  simpa [pair] using ((M.active_at L σ hz hd).2.1 i h).1

private theorem charge_child (τ : Y → ℕ) (hn : M.OneNeighbor v x) (w : V → ℝ)
    (hu : Palette.Generic (fun j : Y => w j.val)) (g : U → ℝ) (u : U)
    (hc : γ ∈ p ∨ u.val x ∉ p) :
    mix ((N).rows J τ) ((N).pairRows J τ p)
      (fun k => ((N).trees J τ k).image (includeSet v)) (clean w (M.spare L)) g u =
      mix ((N).rows J τ) ((N).pairRows J τ p) ((N).trees J τ)
        (net x γ p (fun j => w j.val) ((N).spare J)) g u := by
  refine sum_congr rfl fun k hk => ?_
  dsimp only
  by_cases hz : (N).rows J τ k u = 0
  · rw [hz, zero_mul, zero_mul]
  let r := fun j : Y => w j.val
  have he := (N).trees_nonempty J τ k
  have hx := charge_at τ x k u (mem_filter.mp hk).2 hz hc (choose_spec r he).1
  rw [clean,net,image_min_eq (includeSet v) (fun d => sum_includeSet v d w) hu he,
    one_spare hn, factor_image (includeSet v) (r := r) (fun d => sum_includeSet v d w) he,
    if_congr hx rfl rfl]

private theorem charge_pin (τ : Y → ℕ) (hn : M.OneNeighbor v x) (w : V → ℝ)
    (hu : Palette.Generic (fun j : Y => w j.val)) (g : U' → ℝ) (u : U') (p : Finset ℕ) :
    mix ((N).rows K τ) ((N).pairRows K τ p)
      (fun k => ((N).trees K τ k).image (includeSet v)) (clean w (M.spare L)) g u =
      mix ((N).rows K τ) ((N).pairRows K τ p) ((N).trees K τ)
        (clean (fun j => w j.val) ((N).spare K)) g u := by
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  let r := fun j : Y => w j.val
  have he := (N).trees_nonempty K τ k
  have hx : x ∉ chooseMin r ((N).trees K τ k) := by
    have h := (N).mark_active K τ k (choose_spec r he).1 (fun _ => false)
    exact (((N).active_pinList_iff J x γ (Pinning.Cube.spec k.1.1).2.1 _).mp h).2
  rw [clean,clean,image_min_eq (includeSet v) (fun d => sum_includeSet v d w) hu he,
    spare_pin hn _ hx, factor_image (includeSet v) (r := r) (fun d => sum_includeSet v d w) he]

private theorem charge_leaf (τ : Y → ℕ) (hn : M.OneNeighbor v x) (hl : L v = {α,β})
    (ha : α ≠ β) (w : V → ℝ) (hw : w v = 0)
    (hu : Palette.Generic (fun j : Y => w j.val)) (g : U → ℝ) (u : U) (hc : γ ∉ p) :
    mix ((N).rows J τ) ((N).pairRows J τ p)
      (fun k => ((N).trees J τ k).image (leafSet v x)) (clean w (M.spare L)) g u =
      mix ((N).rows J τ) ((N).pairRows J τ p) ((N).trees J τ)
        (net x γ p (fun j => w j.val) ((N).spare J)) g u := by
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  let r := fun j : Y => w j.val
  have he := (N).trees_nonempty J τ k
  rw [clean,net,image_min_eq (leafSet v x) (fun d => mass_leafSet x d hw) hu he,
    leaf_spare hn hl ha, factor_image (leafSet v x) (r := r) (fun d => mass_leafSet x d hw) he,
    if_neg (fun h => hc h.1), sub_zero]

private theorem charge_move (σ : V → ℕ) (τ : Y → ℕ)
    (hn : M.OneNeighbor v x) (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : L v = {α,β}) (hp : p ∈ T.powersetCard 2)
    (w : V → ℝ) (hw : w v = 0) (hu : Palette.Generic (fun j : Y => w j.val))
    (f : X → ℝ) (g : U → ℝ) (hfg : ∀ s : X, ∀ u : U, (∀ j : Y, s.val j.val = u.val j) → f s = g u)
    {s : X} {u : U} (hc : ∀ j : Y, s.val j.val = u.val j)
    (hcase : s.val v ∉ p ∨ s.val x.val ∉ p ∨ p ⊆ L v) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (clean w (M.spare L)) f s =
      mix ((N).rows J τ) ((N).pairRows J τ p) ((N).trees J τ)
        (net x γ p (fun j => w j.val) ((N).spare J)) g u := by
  obtain ⟨hpt,hpc⟩ := mem_powersetCard.mp hp
  by_cases h : s.val v ∉ p ∨ s.val x.val ∉ p
  · have hh : Passive M v L J p s.val u.val := by
      rcases h with h | h
      · exact passive_outside hc h
      · exact passive_isolated hc (fun j hj => by rw [(hn.adj j).mp hj]; exact h)
    rw [passive_mix M v L J σ τ hpc _ f g (fun _ _ h => hfg _ _ h.color) hh]
    apply charge_child τ hn w hu g u
    rcases h with h | h
    · left
      by_contra hnγ
      have hsub : p ⊆ L v := by
        intro z hz
        have hz' := hpt hz
        rw [hT,mem_insert,mem_insert,mem_singleton] at hz'
        rw [hl,mem_insert,mem_singleton]
        exact hz'.imp_right fun h => h.resolve_right fun he => hnγ (he ▸ hz)
      have he : p = L v := eq_of_subset_of_card_le hsub (by rw [hl,hpc]; simp [ha])
      exact h (he.symm ▸ ((mem_Ω_iff ..).mp s.property).1 v)
    · right
      rw [← hc x]
      exact h
  push Not at h
  have hsub := (hcase.resolve_left (not_not_intro h.1)).resolve_left (not_not_intro h.2)
  have hh := hn.leafMatch hc h.1 h.2
  rw [leaf_mix M v x L σ τ hpc hsub _ f g (fun _ _ h => hfg _ _ h.color) hh]
  apply charge_leaf τ hn hl ha w hw hu g u
  intro hγ
  have hh := hsub hγ
  simp [hl,Ne.symm hb,Ne.symm hg] at hh

private theorem charge_move_pin (σ : V → ℕ) (τ : Y → ℕ) (hn : M.OneNeighbor v x)
    (hp : p ∈ T.powersetCard 2) (w : V → ℝ) (hu : Palette.Generic (fun j : Y => w j.val))
    (f : X → ℝ) (g : U' → ℝ)
    (hfg : ∀ s : X, ∀ u : U', (∀ j : Y, s.val j.val = u.val j) → f s = g u)
    {s : X} {u : U'} (hc : ∀ j : Y, s.val j.val = u.val j)
    (hv : s.val v ∈ p) (hcase : ¬ p ⊆ L v ∨ s.val x.val ∉ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (clean w (M.spare L)) f s =
      mix ((N).rows K τ) ((N).pairRows K τ p) ((N).trees K τ)
        (clean (fun j => w j.val) ((N).spare K)) g u := by
  rw [twoLeafMix σ τ hn (mem_powersetCard.mp hp).2 _ f g hfg hc hv hcase]
  exact charge_pin τ hn w hu g u p

/-- The deletion and its pinned restriction pay the parent cost, with the
two winning-tree charges at the neighbor still available. -/
theorem twoLeafCharge (σ : V → ℕ) (τ : Y → ℕ)
    (hn : M.OneNeighbor v x) (hL : ∀ i, L i ⊆ T)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : L v = {α,β}) (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e → (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (d : M.Mode L σ → Finset V) (hd : Wins (M.trees L σ) (fun D => ∑ i ∈ D, w i) d)
    (f : X → ℝ) (g : U → ℝ) (g' : U' → ℝ)
    (hfg : ∀ s : X, ∀ u : U, (∀ j : Y, s.val j.val = u.val j) → f s = g u)
    (hfg' : ∀ s : X, ∀ u : U', (∀ j : Y, s.val j.val = u.val j) → f s = g' u) :
    let r := fun j : Y => w j.val
    let d₀ := fun k => chooseMin r ((N).trees J τ k)
    let d₁ := fun k => chooseMin r ((N).trees K τ k)
    cost (fun k => ∑ j ∈ d k, M.spare L j) (slow (M.rows L σ) (M.weight L σ w) f) ≤
      cost (fun k => ∑ j ∈ d₀ k, (N).spare J j) (slow ((N).rows J τ) ((N).weight J τ r) g) +
      cost (fun k => ∑ j ∈ d₁ k, (N).spare K j) (slow ((N).rows K τ) ((N).weight K τ r) g') -
      ((N).assigned J τ x {α,γ} r g + (N).assigned J τ x {β,γ} r g) := by
  intro r d₀ d₁
  have hr := generic_delete v hu
  have hJ : ∀ j : Y, J j ⊆ T := fun j => hL j.val
  have hK : ∀ j : Y, K j ⊆ T := by
    intro j
    unfold Palette.TwoLeaf.pinList
    split
    · exact inter_subset_left.trans (hJ j)
    · exact hJ j
  have h₀ := cost_net_le τ hJ hT ha hb hg x r g
  rw [add_sub_right_comm]
  refine le_trans ?_ (add_le_add_left h₀ _)
  have he : d = fun k => chooseMin w (M.trees L σ k) :=
    funext fun k => (M.chooseMin_eq L σ v w hw hu d hd k).symm
  rw [he,cost_clean M L σ hL]
  unfold d₁
  rw [cost_clean N K τ hK, ← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun p hp => ?_
  apply sumTwoLeaf hn hL hT ha hb hg hl hp
  · intro s u hc hcase
    exact congrArg₂ (· * ·) (charge_move σ τ hn hT ha hb hg hl hp w hw hr f g hfg hc hcase)
      (hfg s u hc)
  · intro s u hc hv hcase
    exact congrArg₂ (· * ·) (charge_move_pin σ τ hn hp w hr f g' hfg' hc hv hcase)
      (hfg' s u hc)

end

end Endpoint.Multi
