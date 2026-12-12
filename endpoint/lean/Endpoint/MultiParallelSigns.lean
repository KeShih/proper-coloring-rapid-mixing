import Endpoint.DoublePull
import Endpoint.MultiChargesDef
import Endpoint.MultiTwoLeafPinMap
import Endpoint.MultiTwoLeafPinRows

/-! # Squared currents lost by fixing one endpoint in a multigraph -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy Endpoint.Palette.TwoLeaf Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Multi

noncomputable section

section Spectrum

variable {K S K' S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq K] [DecidableEq K']
    [DecidableEq D] [Fintype D]
    {R : S → S' → Prop} {ψ : K → S → ℝ} {φ : K' → S' → ℝ}
    {P : Finset K} {Q : Finset K'} {m : K → Finset D} {n : K' → Finset D}

private theorem filter_exact {J : Type*} {d : D} {F : Finset D} (hd : d ∈ F)
    (C : Finset J) (u : J → Finset D) :
    (C.filter fun k => d ∈ u k ∧ ∀ j ∈ univ, (j ∈ u k ↔ j ∈ F)) =
      C.filter fun k => u k = F := by
  ext k
  simp only [mem_filter, mem_univ, forall_true_left]
  exact ⟨fun h => ⟨h.1, Finset.ext h.2.2⟩, fun h =>
    ⟨h.1, h.2.symm ▸ hd, fun _ => by rw [h.2]⟩⟩

/-- For a multiplier vanishing on the empty mask, the projections onto
individual marks determine the operator even when all marks can disappear. -/
private theorem combine_zero (hp : Ortho ψ P) (hq : Ortho φ Q)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (w : Finset D → ℝ) (hw : w ∅ = 0) (f : S → ℝ) (g : S' → ℝ)
    (hf : ∀ x y, R x y → f x = g y) {x : S} {y : S'} (hr : R x y) :
    mix ψ P m w f x = mix φ Q n w g y := by
  rw [mix_eq, mix_eq]
  refine sum_congr rfl fun F _ => ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
  · simp [hw]
  let A := fun U : Finset D => P.filter fun k => d ∈ m k ∧ ∀ j ∈ U, (j ∈ m k ↔ j ∈ F)
  let B := fun U : Finset D => Q.filter fun k => d ∈ n k ∧ ∀ j ∈ U, (j ∈ n k ↔ j ∈ F)
  have ha (U) : Intertwine R ψ φ (A U) (B U) := by
    induction U using Finset.induction_on with
    | empty => simpa [A,B] using h d
    | @insert a U _ ih =>
      convert tighten hp hq h (filter_subset _ _) (filter_subset _ _) ih a (a ∈ F) using 1 <;>
        ext k <;> simp [A,B,and_comm,and_left_comm]
  rw [← filter_exact hd P m, ← filter_exact hd Q n]
  exact congrArg (· * w F) (ha univ f g hf x y hr)

end Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ) (w : V → ℝ) (x : V) (g : (V → ℕ) → ℝ)
  {p : Finset ℕ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "K" => M.Mode L σ
local notation "J" a => Function.update L x (singleton a : Finset ℕ)

private def kept (x : V) (A : Finset (Finset V)) := A.filter fun d => x ∉ d

private lemma pin_active {a b : ℕ} (hab : a ≠ b) (d : Finset V) (c : ↥(L x))
    (u : V → ℕ) :
    M.Active (J c.val) u a b d ↔ M.Active L u a b d ∧ x ∉ d := by
  have he : (J c.val) = pinList L x c.val := by
    funext j
    by_cases hj : j = x
    · subst j
      simp [pinList,c.property]
    · simp [pinList,hj]
  rw [he]
  exact M.active_pinList_iff L x c.val hab d

private lemma pin_mark {a b : ℕ} (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (c : ↥(L x)) (d : Finset V) :
    Intertwine (fun (s : X) (t : ↥(Ω M.support (J c.val))) => s.val = t.val)
      (M.rows L σ) (M.rows (J c.val) σ)
      ((M.pairRows L σ {a,b}).filter fun k => d ∈ kept x (M.trees L σ k))
      ((M.pairRows (J c.val) σ {a,b}).filter fun k => d ∈ M.trees (J c.val) σ k) := by
  intro f f' hf s t he
  have ha : M.Active (J c.val) t.val a b d ↔ M.Active L s.val a b d ∧ x ∉ d := by
    rw [he]
    exact M.pin_active L x hab d c _
  by_cases hx : x ∈ d
  · change _ = M.one (J c.val) σ {a,b} d f' t
    rw [M.one_absent _ _ hab hpick f' t (fun h => (ha.mp h).2 hx)]
    simp [kept,hx,proj]
  have hkeep : ((M.pairRows L σ {a,b}).filter fun k => d ∈ kept x (M.trees L σ k)) =
      ((M.pairRows L σ {a,b}).filter fun k => d ∈ M.trees L σ k) := by
    ext; simp [kept,hx]
  rw [hkeep]
  change M.one L σ {a,b} d f s = M.one (J c.val) σ {a,b} d f' t
  by_cases h : M.Active L s.val a b d
  · have h' := ha.mpr ⟨h,hx⟩
    obtain ⟨s',hs,hs'⟩ := M.present L σ (active_valid hab hpick h) f s h
    obtain ⟨t',ht,ht'⟩ := M.present _ σ (active_valid hab hpick h') f' t h'
    have hst : s'.val = t'.val := by funext j; rw [hs,ht,he]
    rw [hs',ht',hf s' t' hst,hf s t he]
  · rw [M.one_absent L σ hab hpick f s h,
      M.one_absent _ _ hab hpick f' t (fun k => h (ha.mp k).1)]

lemma pin_pull_value (c : ↥(L x)) (t : ↥(Ω M.support (J c.val))) :
    (pinPull (M := M) x L c.property t).val = t.val := by
  unfold pinPull
  generalize (mem_Ω_iff ..).mp t.property = h
  cases h
  rfl

private lemma pin_mix (hp : p.card = 2) (c : ↥(L x)) (t : ↥(Ω M.support (J c.val)))
    (u : Finset (Finset V) → ℝ) (hu : u ∅ = 0) :
    mix (M.rows (J c.val) σ) (M.pairRows (J c.val) σ p) (M.trees (J c.val) σ)
      u (fun z => g z.val) t =
      mix (M.rows L σ) (M.pairRows L σ p) (fun k => kept x (M.trees L σ k))
        u (fun s => g s.val) (pinPull (M := M) x L c.property t) := by
  symm
  refine combine_zero (R := fun (s : X) (u : ↥(Ω M.support (J c.val))) => s.val = u.val)
    (M.pair_ortho L σ p) (M.pair_ortho _ σ p) ?_ _ ?_ _ _
    (fun _ _ h => congrArg g h) (M.pin_pull_value L x c t)
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
    rcases Cube.pick_mem a b with ha|hb
    · exact M.pin_mark L σ x hab ha c
    · rw [pair_comm a b]
      exact M.pin_mark L σ x hab.symm ((Cube.pick_comm b a).trans hb) c
  · exact hu

theorem pin_mix_outside (hp : p.card = 2) (a : ↥(L x)) (ha : a.val ∉ p)
    (t : ↥(Ω M.support (J a.val))) (u : Finset (Finset V) → ℝ) :
    mix (M.rows (J a.val) σ) (M.pairRows (J a.val) σ p) (M.trees (J a.val) σ)
      u (fun z => g z.val) t =
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) u (fun s => g s.val)
      (pinPull (M := M) x L a.property t) := by
  let u' := fun A => if A = ∅ then 0 else u A
  have hu (A) (hA : A.Nonempty) : u' A = u A := if_neg hA.ne_empty
  refine Eq.trans ?_ ((M.pin_mix L σ x g hp a t u' (by simp [u'])).trans ?_)
  · unfold mix
    exact sum_congr rfl fun k _ => by rw [hu _ (M.trees_nonempty _ _ k)]
  · unfold mix
    refine sum_congr rfl fun k hk => ?_
    by_cases hh : M.rows L σ k (pinPull (M := M) x L a.property t) = 0
    · simp [hh]
    have hkeep : kept x (M.trees L σ k) = M.trees L σ k := by
      apply filter_true_of_mem
      intro d hd hx
      have hact := M.active_at L σ hh hd
      have hmem : (pinPull (M := M) x L a.property t).val x ∈ p := by
        rw [← (mem_filter.mp hk).2]
        simpa [pair] using (hact.2.1 x hx).1
      rw [M.pin_pull_value L x a t, pin_value (M := M) x L t] at hmem
      exact ha hmem
    simp only [hkeep,hu _ (M.trees_nonempty L σ k)]

theorem pin_action_outside (hp : p.card = 2) (a : ↥(L x)) (ha : a.val ∉ p)
    (t : ↥(Ω M.support (J a.val))) :
    M.doubleAction (J a.val) σ w p (fun z => g z.val) t =
      M.doubleAction L σ w p (fun s => g s.val) (pinPull (M := M) x L a.property t) := by
  rw [← mix_doubleAction, ← mix_doubleAction]
  exact M.pin_mix_outside L σ x g hp a ha t (factor w)

private lemma sum_pins (F : X → ℝ) :
    ∑ a : ↥(L x), ∑ t : ↥(Ω M.support (J a.val)), F (pinPull (M := M) x L a.property t)
      = ∑ s : X, F s := by
  let col (s : X) : ↥(L x) := ⟨s.val x,((mem_Ω_iff ..).mp s.property).1 x⟩
  rw [← sum_fiberwise_of_maps_to (fun s _ => mem_univ (col s)) F]
  refine sum_congr rfl fun a _ => ?_
  refine sum_bij (fun t _ => pinPull (M := M) x L a.property t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _
    refine mem_filter.mpr ⟨mem_univ _,Subtype.ext ?_⟩
    change (pinPull (M := M) x L a.property t).val x = a.val
    rw [M.pin_pull_value L x a t, pin_value (M := M) x L t]
  · intro t _ u _ h
    apply Subtype.ext
    rw [← M.pin_pull_value L x a t, ← M.pin_pull_value L x a u, h]
  · intro s hs
    have ha : s.val x = a.val := congrArg Subtype.val (mem_filter.mp hs).2
    have hm : s.val ∈ Ω M.support (J a.val) := by
      rw [← ha]
      obtain ⟨hl,he⟩ := (mem_Ω_iff ..).mp s.property
      refine (mem_Ω_iff ..).mpr ⟨fun i => ?_,he⟩
      by_cases h : i = x
      · simp [h]
      · simpa [h] using hl i
    exact ⟨⟨_,hm⟩,mem_univ _,Subtype.ext (M.pin_pull_value L x a _)⟩

private lemma factor_kept (hw : ∀ j, 0 < w j) (k : K) :
    0 ≤ factor w (kept x (M.trees L σ k)) ∧
    factor w (kept x (M.trees L σ k)) ≤ factor w (M.trees L σ k) := by
  have hpos (d) (hd : d ∈ M.trees L σ k) : 0 < ∑ j ∈ d, w j :=
    sum_pos (fun j _ => hw j) (M.mark_nonempty L σ k hd)
  obtain ⟨hm,hmin⟩ := choose_spec w (M.trees_nonempty L σ k)
  rcases (kept x (M.trees L σ k)).eq_empty_or_nonempty with he|he
  · rw [he, show factor w ∅ = 0 by simp [factor,chooseMin]]
    exact ⟨le_rfl,(inv_pos.mpr (hpos _ hm)).le⟩
  obtain ⟨hd,_⟩ := choose_spec w he
  have hd' := (mem_filter.mp hd).1
  exact ⟨(inv_pos.mpr (hpos _ hd')).le,inv_anti₀ (hpos _ hm) (hmin _ hd')⟩

private def adjust (k : K) := coeff (M.rows L σ) (fun s => g s.val) k *
  (factor w (kept x (M.trees L σ k)) - factor w (M.trees L σ k))

private lemma adjust_zero {k : K} (hx : x ∉ chooseMin w (M.trees L σ k)) :
    M.adjust L σ w x g k = 0 := by
  have hh := choose_spec w (M.trees_nonempty L σ k)
  have hm : chooseMin w (M.trees L σ k) ∈ kept x (M.trees L σ k) :=
    mem_filter.mpr ⟨hh.1,hx⟩
  obtain ⟨ha,hb⟩ := choose_spec w (show (kept x (M.trees L σ k)).Nonempty from ⟨_,hm⟩)
  have he : factor w (kept x (M.trees L σ k)) = factor w (M.trees L σ k) :=
    congrArg Inv.inv (le_antisymm (hb _ hm) (hh.2 _ (mem_filter.mp ha).1))
  simp [adjust,he]

private lemma adjust_sum (hw : ∀ j, 0 < w j) (p : Finset ℕ) :
    ∑ k ∈ M.pairRows L σ p, (M.adjust L σ w x g k)^2 ≤
      M.winCharge L σ w p x x (fun s => g s.val) := by
  unfold winCharge
  rw [sum_filter]
  apply sum_le_sum
  intro k hk
  by_cases hx : x ∈ chooseMin w (M.trees L σ k)
  · have hm := (choose_spec w (M.trees_nonempty L σ k)).1
    have hcolor : k.1.1.val.1 x ∈ p := by
      have h := ((M.mark_active L σ k hm (fun _ => false)).2.1 x hx).1
      rw [← (mem_filter.mp hk).2]
      simp only [pair,mem_insert,mem_singleton]
      exact (Cube.in_pair (join k.1 (fun _ => false)) x).mp h
    rw [if_pos ⟨hx,hcolor⟩]
    obtain ⟨hlo,hhi⟩ := M.factor_kept L σ w x hw k
    unfold adjust slow
    rw [div_eq_mul_inv, ← multi_factor, mul_pow, mul_pow]
    have he (a b : ℝ) : (a - b)^2 = (b - a)^2 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr hhi) (sub_le_self _ hlo) 2) (sq_nonneg _)
  · simp [hx,M.adjust_zero L σ w x g hx]

private lemma expansion_norm (p : Finset ℕ) (a : K → ℝ) :
    ∑ s : X, (∑ k ∈ M.pairRows L σ p, M.rows L σ k s * a k)^2 =
      ∑ k ∈ M.pairRows L σ p, (a k)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  have h (l : K) (hl : l ∈ M.pairRows L σ p) :
      (∑ s, M.rows L σ l s * a l * (M.rows L σ k s * a k)) =
        (if k = l then (1 : ℝ) else 0) * (a k * a l) := by
    rw [← M.pair_ortho L σ p k hk l hl, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h]
  simp [hk]

/-- Integrating over all pin colors counts each original coloring exactly once.
The two parallel incidences incur twice the winning current. -/
theorem parallel_signs (hp : p.card = 2) (hw : ∀ j, 0 < w j) :
    2 * (∑ a : ↥(L x), ∑ t : ↥(Ω M.support (J a.val)),
      (M.doubleAction (J a.val) σ w p (fun z => g z.val) t -
       M.doubleAction L σ w p (fun s => g s.val) (pinPull (M := M) x L a.property t))^2) ≤
    2 * M.winCharge L σ w p x x (fun s => g s.val) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (M.adjust_sum L σ w x g hw p)
  rw [← M.expansion_norm L σ p, ← M.sum_pins L x]
  apply le_of_eq
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
  rw [← mix_doubleAction, ← mix_doubleAction,
    M.pin_mix L σ x g hp a t (factor w) (by simp [factor,chooseMin])]
  apply congrArg (fun u : ℝ => u^2)
  unfold mix
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by simp only [adjust,mul_sub]

end
end Endpoint.Multi
