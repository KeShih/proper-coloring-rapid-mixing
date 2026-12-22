import Endpoint.MultiLeafMap
import Endpoint.DoubleBefore

/-! # The deletion bracket for isolated sites and full-list leaves

The slow generator is the pullback of the generator on the deletion graph.
For the penalty, the same correspondence holds after summing over the
extensions of each child colouring.
-/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ) (v : V)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (fun i : Y => L (Subtype.val i))
local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {u // u ∈ Ω (support (delete M v)) J}
local notation "π" => (offCenter (M := M) (L := L) v)
local notation "A" => (M.rows L σ)
local notation "W" => (M.trees L σ)





theorem leaf_total
    {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    {w : V → ℝ} (hw : w v = 0)
    (τ : Y → ℕ) (g : U → ℝ) (s : X) :
    total A (slow A (M.weight L σ w) (g ∘ π)) s =
    total ((N).rows J τ) (slow ((N).rows J τ) ((N).weight J τ (fun i : Y => w i.val)) g) (π s) := by
  rw [M.total_doubleAction L σ hL,
    (N).total_doubleAction J τ (T := T) (fun i => hL i.val)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨F, hm, hmass, _⟩ := M.leaf_map L σ v hT hL hcase hw τ g (π s) hp
  rw [← mix_doubleAction, ← mix_doubleAction, hm s (mem_filter.mpr ⟨mem_univ _,rfl⟩)]
  exact mix_factor_image (F s) (N) J τ (hmass s) p g (π s)

set_option maxHeartbeats 600000 in
private theorem leaf_clean
    {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    {w : V → ℝ} (hw : w v = 0)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (τ : Y → ℕ) (g : U → ℝ) {p : Finset ℕ} (hp : p ∈ T.powersetCard 2) (z : U) :
    ∑ s ∈ fiber π z, mix A (M.pairRows L σ p) W (clean w (M.spare L)) (g ∘ π) s =
    M.spare L v * mix ((N).rows J τ) ((N).pairRows J τ p) ((N).trees J τ) (clean (fun i : Y => w i.val) ((N).spare J)) g z := by
  obtain ⟨F, hm, hmass, hc⟩ := M.leaf_map L σ v hT hL hcase hw τ g z hp
  rw [sum_congr rfl (fun s hs => hm s hs (clean w (M.spare L)))]
  unfold mix
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  by_cases hz : ((N).rows J τ) k z = 0
  · simp [hz]
  let d := chooseMin (fun i : Y => w i.val) (((N).trees J τ) k)
  have hne := (N).trees_nonempty J τ k
  have hpair (i : Y) (hi : i ∈ d) : z.val i ∈ p := by
    have hmem : d ∈ (N).trees J τ k := (choose_spec (fun i : Y => w i.val) hne).1
    have ha := (N).active_at J τ (k := k) (x := z) (d := d) hz hmem
    have hpk : pair k = p := (mem_filter.mp hk).2
    rw [← hpk, pair, mem_insert, mem_singleton]
    exact (ha.2.1 i hi).1
  have hsum := hc d hpair
  have he (s : X) : clean w (M.spare L) ((((N).trees J τ) k).image (F s)) =
      (∑ i ∈ F s d, M.spare L i) * (factor (fun i : Y => w i.val) (((N).trees J τ) k)) ^ 2 := by
    rw [clean, factor_image (F s) (hmass s) hne,
      image_min_eq (F s) (hmass s) (generic_delete v hu) hne]
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, clean]
  unfold d
  ring

theorem leaf_penalty
    {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    {w : V → ℝ} (hw : w v = 0)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (τ : Y → ℕ) (g : U → ℝ) :
    cost (fun k => ∑ i ∈ chooseMin w (W k), M.spare L i)
      (slow A (M.weight L σ w) (g ∘ π)) =
      M.spare L v * cost (fun k => ∑ i ∈ chooseMin (fun i : Y => w i.val) (((N).trees J τ) k), (N).spare J i)
        (slow ((N).rows J τ) ((N).weight J τ (fun i : Y => w i.val)) g) := by
  rw [M.cost_clean L σ hL, (N).cost_clean J τ (T := T) (fun i => hL i.val), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_fiberwise univ π, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he (s : X) (hs : s ∈ fiber π z) : (g ∘ π) s = g z :=
    congrArg g (mem_filter.mp hs).2
  change (∑ s ∈ fiber π z, mix A (M.pairRows L σ p) W (clean w (M.spare L))
    (g ∘ π) s * (g ∘ π) s) = _
  rw [sum_congr rfl (fun s hs => congrArg
    (mix A (M.pairRows L σ p) W (clean w (M.spare L)) (g ∘ π) s * ·) (he s hs)),
    ← sum_mul, M.leaf_clean L σ v hT hL hcase hw hu τ g hp z, mul_assoc]

private theorem leaf_norm
    {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    {w : V → ℝ} (hw : w v = 0)
    (τ : Y → ℕ) (g : U → ℝ) :
    ∑ s, (total A (slow A (M.weight L σ w) (g ∘ π)) s) ^ 2 =
    M.spare L v * ∑ z, (total ((N).rows J τ) (slow ((N).rows J τ) ((N).weight J τ (fun i : Y => w i.val)) g) z) ^ 2 := by
  rw [← sum_fiberwise univ π, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  let b := total ((N).rows J τ) (slow ((N).rows J τ) ((N).weight J τ (fun i : Y => w i.val)) g)
  have he (s : X) (hs : s ∈ fiber π z) :
      (total A (slow A (M.weight L σ w) (g ∘ π)) s) ^ 2 = (b z) ^ 2 := by
    rw [M.leaf_total L σ v hT hL hcase hw τ g s, (mem_filter.mp hs).2]
  have hcard := M.leaf_count L v hL hcase z
  unfold fiber at he hcard
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, hcard]

/-- The boundary inequality for an isolated vertex or a leaf carrying all
three colours. The proof uses the induction hypothesis only on deletion. -/
theorem leaf_bracket (ih : Before.{u} (Fintype.card V))
    {T : Finset ℕ} (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (v : V) (hr : 0 < M.spare L v)
    (hcase : M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T)
    (w : V → ℝ) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (d : M.Mode L σ → Finset V) (hd : Wins W (fun E => ∑ i ∈ E, w i) d) :
    Bracket A (M.weight L σ w) (fun k => ∑ i ∈ d k, M.spare L i)
      (M.project L v) (M.spare L v) := by
  intro u z hz a
  let τ : {i : V // i ≠ v} → ℕ := fun i => σ i.val
  have surj := M.leaf_surjective L v hL hcase hr
  let g : ↥(Ω (M.delete v).support (fun i => L i.val)) → ℝ := fun y => u (M.project L v (surj y).choose)
  have hg : u ∘ M.project L v = g ∘ (offCenter (M := M) (L := L) v) := by
    funext s
    apply congrArg u
    exact (M.project_eq L v ..).mpr
      ((M.offCenter_eq L v ..).mp (surj ((offCenter (M := M) (L := L) v) s)).choose_spec.symm)
  have hc (k) : d k = chooseMin w (W k) := (M.chooseMin_eq L σ v w hw hu d hd k).symm
  have hbound := M.before_delete v ih hT.le hL hp hu τ
  have hslow := hbound (fun k => chooseMin (fun i : {i : V // i ≠ v} => w i.val) ((trees (M.delete v) (fun i : {i : V // i ≠ v} => L i.val) τ) k))
    (fun k => choose_spec (fun i : {i : V // i ≠ v} => w i.val) (((M.delete v)).trees_nonempty (fun i : {i : V // i ≠ v} => L i.val) τ k)) g
  have hcost : cost (fun k => ∑ i ∈ d k, M.spare L i) a ≤
      2 * ∑ s, (total A a s) ^ 2 := by
    unfold a
    simp_rw [hc, hg]
    rw [M.leaf_penalty L σ v hT hL hcase hw hu τ g,
      M.leaf_norm L σ v hT hL hcase hw τ g, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hslow hr.le
  refine hcost.trans ?_
  rw [← sum_fiberwise univ (M.project L v), ← sum_fiberwise univ (M.project L v)
    (fun i => (total A a i + z i) ^ 2), mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨s, rfl⟩ := M.project_surjective L v j
  let b := total (rows (M.delete v) (fun i : {i : V // i ≠ v} => L i.val) τ) (slow (rows (M.delete v) (fun i : {i : V // i ≠ v} => L i.val) τ) (((M.delete v)).weight (fun i : {i : V // i ≠ v} => L i.val) τ (fun i : {i : V // i ≠ v} => w i.val)) g)
  have he (t : X) (ht : t ∈ fiber (M.project L v) (M.project L v s)) :
      total A a t = b ((offCenter (M := M) (L := L) v) s) := by
    unfold a
    rw [hg, M.leaf_total L σ v hT hL hcase hw τ g t,
      (M.offCenter_eq L v ..).mpr ((M.project_eq L v ..).mp (mem_filter.mp ht).2)]
  unfold fiber at he ⊢
  rw [sum_congr rfl (fun t ht => congrArg (· ^ 2) (he t ht)),
      sum_congr rfl (fun t ht => congrArg (fun y => (y + z t) ^ 2) (he t ht))]
  exact constant_fiber (hz _) (b ((offCenter (M := M) (L := L) v) s)) (M.leaf_project_count L v hL hcase _).ge

end Endpoint.Multi
