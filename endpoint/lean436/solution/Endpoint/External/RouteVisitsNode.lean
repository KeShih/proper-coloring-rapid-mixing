import Endpoint.External.RouteExploreDefs
import Endpoint.External.ReconstructionHidden
import Endpoint.External.CompressionTransfer
import Endpoint.External.DonorDefs

/-! # Block records at a visit and `route:hidden`

Fix the exploration data `E` (pair `p = {a, b}`), the draw denominator `A`
(`A = ⌊a q⌋`) and a visited colouring `y`. A *visible user* is a site whose
colour in `y` belongs to `p` (`vis`).

The record of a discovered block `β` at a visit (`route.tex`, "Recovering the
original coloring") is its original labelled support `z` (a `Discovery.Node`)
together with a flag (`Flag`) telling whether its island has been compressed
and whether the donor vector has been drawn (pair `e`, pending or performed
replacement). Its raw weight `rawF` is the product of the factors of the route
labels belonging to the block, times the consistency of the reading of `y`:

* island, flag `plain`: the users are exactly the visible users (`rows z = vis ∩ Y`);
* `comp`: more than `127` users and the retained support `R(z)` is exactly the
  visible users; weight `ω(z) = ∏_{deleted} C/(D_v+1)` (`route:reverse`);
* `pend e`, `pendComp e`: the same readings, times the pair weight
  `c_v = e^{1/4} 8/((q-2)(q-3))` (the factor of the donor vector per island,
  `route:vector`);
* `repl e`, `replComp e`: after the replacement `(a e.1)(b e.2)` the users of `z`
  (resp. `R(z)`) are the positions with a colour of `e` (`visPair`), times `c_v`
  (and `ω`);
* satellites: the visible satellites are original users, every other original user
  has moved, weight `2/A` each (`satW`); a singleton block likewise (`sglW`).

`psi = Σ_flags rawF / (C₅ 2^{|z|})` is the normalised weight. The two estimates of
`route:hidden`:

* `psi_sum`: for every core block, `Σ_z psi(β, z) ≤ 1`;
* `psi_hidden`: for positions `V' ⊆ β` with no visible user, the records with an
  original user in `V'` weigh at most `C₇ (|V'|/q + A_β(V'; y))`.

Proofs: `two_class_records`, `deleted_hits_subsets`, `replaced_hit` and
`subset_sum_le` of `ReconstructionHidden` on the island-induced graph, the bound
`|sat i| ≤ 2 λ_∂ q` (`sat_card`) and `|donorPairs| = (q-2)(q-3)`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.Donor

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The visible users of the pair `{a, b}` in `y`. -/
def vis (a b : ℕ) (y : W → ℕ) : Finset W := univ.filter fun v => y v = a ∨ y v = b

/-- The positions of `Y` carrying a colour of the pair `e` in `y`. -/
def visPair (Y : Finset W) (e : ℕ × ℕ) (y : W → ℕ) : Finset W :=
  Y.filter fun v => y v = e.1 ∨ y v = e.2

/-- The number of users of a labelled support. -/
def ksz (z : Finset W × Finset W) : ℕ := z.1.card + z.2.card

variable (G) in
/-- The retained support `R(z)` on the island `Y` (as in `Setup.RA`, `Setup.RB`). -/
def retained (Y : Finset W) (z : Finset W × Finset W) : Finset W × Finset W :=
  (retainedA (islandGraph G Y) z.1 z.2, retainedB (islandGraph G Y) z.1 z.2)

variable (G) in
/-- The deletion factor `ω(z) = ∏_{v ∈ z \ R(z)} C/(D_v + 1)` (the factor of a
compression label). -/
def omega (Y : Finset W) (z : Finset W × Finset W) : ℝ :=
  islandFactor G Y releaseC.{u} (z.1 \ (retained G Y z).1) *
    islandFactor G Y releaseC.{u} (z.2 \ (retained G Y z).2)

variable (G) in
/-- A labelled support inside `B` with disjoint independent classes. -/
def ValidSupp (B : Finset W) (z : Finset W × Finset W) : Prop :=
  z.1 ⊆ B ∧ z.2 ⊆ B ∧ Disjoint z.1 z.2 ∧ (∀ u ∈ z.1, ∀ v ∈ z.1, ¬ G.Adj u v) ∧
    (∀ u ∈ z.2, ∀ v ∈ z.2, ¬ G.Adj u v)

instance (B : Finset W) (z : Finset W × Finset W) : Decidable (ValidSupp G B z) := by
  unfold ValidSupp; infer_instance

/-- The state of an island at a visit. -/
inductive Flag
  | plain
  | comp
  | pend (e : ℕ × ℕ)
  | pendComp (e : ℕ × ℕ)
  | repl (e : ℕ × ℕ)
  | replComp (e : ℕ × ℕ)
  deriving DecidableEq

/-- The flags available for the pair `{a, b}`. -/
def flagSet (q a b : ℕ) : Finset Flag :=
  {Flag.plain, Flag.comp} ∪ (donorPairs q a b).image Flag.pend ∪
    (donorPairs q a b).image Flag.pendComp ∪ (donorPairs q a b).image Flag.repl ∪
      (donorPairs q a b).image Flag.replComp

/-- The weight of one donor pair, `c_v = e^{1/4} 8/((q-2)(q-3))`. -/
def cv (q : ℕ) : ℝ := Real.exp (1 / 4) * (8 / (((q : ℝ) - 2) * ((q : ℝ) - 3)))

variable (G q) in
/-- The weight of the reading of an island under a flag. -/
def islandF (a b : ℕ) (Y : Finset W) (z : Finset W × Finset W) (y : W → ℕ) : Flag → ℝ
  | .plain => if rows z = vis a b y ∩ Y then 1 else 0
  | .comp => if 127 < ksz z ∧ rows (retained G Y z) = vis a b y ∩ Y then omega G Y z else 0
  | .pend _ => cv q * if rows z = vis a b y ∩ Y then 1 else 0
  | .pendComp _ => cv q *
      if 127 < ksz z ∧ rows (retained G Y z) = vis a b y ∩ Y then omega G Y z else 0
  | .repl e => cv q * if ksz z ≤ 127 ∧ rows z = visPair Y e y then 1 else 0
  | .replComp e => cv q *
      if 127 < ksz z ∧ rows (retained G Y z) = visPair Y e y then omega G Y z else 0

/-- The satellites: visible ones are original users, the others have moved (`2/A` each). -/
def satW (A a b : ℕ) (Sset : Finset W) (z : Finset W × Finset W) (y : W → ℕ) : ℝ :=
  if vis a b y ∩ Sset ⊆ rows z then (2 / (A : ℝ)) ^ ((rows z ∩ Sset) \ vis a b y).card else 0

/-- A singleton block `{s}`. -/
def sglW (A a b : ℕ) (s : W) (z : Finset W × Finset W) (y : W → ℕ) : ℝ :=
  if z = (∅, ∅) then (if s ∈ vis a b y then 0 else 1)
  else if z = ({s}, ∅) ∨ z = (∅, {s}) then (if s ∈ vis a b y then 1 else 2 / (A : ℝ))
  else 0

variable (E : Explorer G q) (A : ℕ) (y : W → ℕ)

/-- The raw weight of a block record with a flag. -/
def rawF : Fin E.F.N ⊕ W → Finset W × Finset W → Flag → ℝ
  | Sum.inl i, z, fl =>
      if ValidSupp G (E.sb i) z then
        islandF G q E.a E.b (E.F.Y i) (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) y fl *
          satW A E.a E.b (E.sat i) z y
      else 0
  | Sum.inr s, z, fl => if fl = Flag.plain then sglW A E.a E.b s z y else 0

/-- The normalising constant `C₅` (flags, pairs, deleted users, satellites). -/
def C5 (af : ℝ) : ℝ :=
  2 * (1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4)) * Real.exp (8 * E.lam / af)

/-- The constant `C₇` of `route:hidden`. -/
def C7 (E : Explorer G q) (af : ℝ) : ℝ :=
  8 / af + 256 * (1 + releaseC.{u}) * Real.exp (2 * releaseC.{u} + 1) + 0 * E.lam

/-- The labelled supports of a block. -/
def supps (β : Fin E.F.N ⊕ W) : Finset (Finset W × Finset W) :=
  (E.bset β).powerset ×ˢ (E.bset β).powerset

/-- The normalised weight of a block record (flags summed). -/
def psi (af : ℝ) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) : ℝ :=
  (∑ fl ∈ flagSet q E.a E.b, rawF E A y β z fl) / (C5 E af * 2 ^ ksz z)

variable {E A y}

private lemma rC_nonneg : (0 : ℝ) ≤ releaseC.{u} := releaseC_pos.le

private lemma cv_nonneg (hq : 4 ≤ q) : 0 ≤ cv q := by
  unfold cv
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (0:ℝ) < (q:ℝ) - 2 := by linarith
  have h2 : (0:ℝ) < (q:ℝ) - 3 := by linarith
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (mul_pos h1 h2).le)

private lemma islandFactor_nn (Y S : Finset W) : 0 ≤ islandFactor G Y releaseC.{u} S :=
  prod_nonneg fun _ _ => div_nonneg rC_nonneg (by positivity)

private lemma omega_nn (Y : Finset W) (z : Finset W × Finset W) : 0 ≤ omega G Y z :=
  mul_nonneg (islandFactor_nn _ _) (islandFactor_nn _ _)

private lemma islandF_nn (hq : 4 ≤ q) (a b : ℕ) (Y : Finset W) (z : Finset W × Finset W)
    (y : W → ℕ) (fl : Flag) : 0 ≤ islandF G q a b Y z y fl := by
  have hc := cv_nonneg hq
  have ho := omega_nn (G := G) Y z
  cases fl <;> simp only [islandF] <;> split_ifs <;>
    first
    | exact le_refl _
    | exact zero_le_one
    | exact ho
    | exact mul_nonneg hc zero_le_one
    | exact mul_nonneg hc (le_refl _)
    | exact mul_nonneg hc ho

private lemma satW_nn (A a b : ℕ) (S : Finset W) (z : Finset W × Finset W) (y : W → ℕ) :
    0 ≤ satW A a b S z y := by
  unfold satW; split_ifs <;> positivity

private lemma sglW_nn (A a b : ℕ) (s : W) (z : Finset W × Finset W) (y : W → ℕ) :
    0 ≤ sglW A a b s z y := by
  unfold sglW; split_ifs <;> positivity

private lemma C5_pos (af : ℝ) : 0 < C5 E af := by
  unfold C5; positivity

theorem rawF_nonneg (hq : 4 ≤ q) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) (fl : Flag) :
    0 ≤ rawF E A y β z fl := by
  cases β with
  | inl i =>
    simp only [rawF]
    split_ifs
    · exact mul_nonneg (islandF_nn hq _ _ _ _ _ _) (satW_nn _ _ _ _ _ _)
    · exact le_refl _
  | inr s =>
    simp only [rawF]
    split_ifs
    · exact sglW_nn _ _ _ _ _ _
    · exact le_refl _

theorem psi_nonneg (hq : 4 ≤ q) {af : ℝ} (haf : 0 < af) (β : Fin E.F.N ⊕ W)
    (z : Finset W × Finset W) : 0 ≤ psi E A y af β z := by
  unfold psi
  exact div_nonneg (sum_nonneg fun fl _ => rawF_nonneg hq β z fl)
    (mul_pos (C5_pos af) (by positivity)).le


/-! ### Generic sums -/

private lemma sum_le_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (ι : α → β) (hmem : ∀ a ∈ s, ι a ∈ t) (hinj : Set.InjOn ι s)
    (hle : ∀ a ∈ s, f a ≤ g (ι a)) (hg : ∀ b ∈ t, 0 ≤ g b) : ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (ι a) := sum_le_sum hle
    _ = ∑ b ∈ s.image ι, g b := (sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b := sum_le_sum_of_subset_of_nonneg
        (fun b hb => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hmem a ha)
        (fun b hb _ => hg b hb)

omit [Fintype W] in
/-- Labellings of a set of rows: `2^{|R|}` disjoint pairs with union `R`. -/
private lemma label_sum (S : Finset W) (φ : Finset W → ℝ) (hφ : ∀ R ∈ S.powerset, 0 ≤ φ R) :
    ∑ w ∈ S.powerset ×ˢ S.powerset,
      (if Disjoint w.1 w.2 then φ (w.1 ∪ w.2) / 2 ^ (w.1.card + w.2.card) else 0) ≤
      ∑ R ∈ S.powerset, φ R := by
  rw [← sum_filter]
  have key : ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p => p.2 ⊆ p.1),
      φ p.1 / 2 ^ p.1.card = ∑ R ∈ S.powerset, φ R := by
    rw [sum_finset_product _ S.powerset (fun R => R.powerset)]
    · refine sum_congr rfl fun R _ => ?_
      show ∑ _a ∈ R.powerset, φ R / 2 ^ R.card = φ R
      rw [sum_const, card_powerset, nsmul_eq_mul]
      push_cast
      field_simp
    · intro p
      simp only [mem_filter, mem_product, mem_powerset]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans h1⟩, h3⟩
  rw [← key]
  refine sum_le_of_injOn (fun w => (w.1 ∪ w.2, w.1)) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, _⟩ := mem_filter.mp hw
    obtain ⟨h1, h2⟩ := mem_product.mp hw
    rw [mem_powerset] at h1 h2
    simp only [mem_filter, mem_product, mem_powerset]
    exact ⟨⟨union_subset h1 h2, h1⟩, subset_union_left⟩
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hu, h1⟩ := h
    have hd : Disjoint w.1 w.2 := (mem_filter.mp hw).2
    have hd' : Disjoint w'.1 w'.2 := (mem_filter.mp hw').2
    have e2 : w.2 = (w.1 ∪ w.2) \ w.1 := by
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
    have e2' : w'.2 = (w'.1 ∪ w'.2) \ w'.1 := by
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd'.symm]
    exact Prod.ext h1 (by rw [e2, e2', hu, h1])
  · intro w hw
    have hd : Disjoint w.1 w.2 := (mem_filter.mp hw).2
    simp only
    rw [card_union_of_disjoint hd]
  · intro p hp
    have := hφ p.1 (mem_product.mp (mem_filter.mp hp).1).1
    positivity

omit [Fintype W] in
private lemma ind_le_sum (s T : Finset W) {c : ℝ} (hc : 0 ≤ c) :
    (if (T ∩ s).Nonempty then c else 0) ≤ ∑ v ∈ s, if v ∈ T then c else 0 := by
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    have hvT := (mem_inter.mp hv).1
    have hvs := (mem_inter.mp hv).2
    calc c = (if v ∈ T then c else 0) := by rw [if_pos hvT]
      _ ≤ _ := single_le_sum (f := fun v => if v ∈ T then c else 0)
          (fun i _ => by split_ifs <;> linarith) hvs
  · exact sum_nonneg fun i _ => by split_ifs <;> linarith

/-! ### Candidates and factors inside an island -/

variable (G) in
private def candY (Y : Finset W) (w : W) : Finset W :=
  (nonnb G Y w).filter fun v => (nonnb G Y w).card ≤ (nonnb G Y v).card

variable (G) in
private def fctY (Y : Finset W) (v : W) : ℝ :=
  releaseC.{u} / ((nonnb G Y v).card + 1)

omit [Fintype W] in
private lemma fctY_nn (Y : Finset W) (v : W) : 0 ≤ fctY G Y v :=
  div_nonneg rC_nonneg (by positivity)

omit [Fintype W] in
private lemma prod_fctY_nn (Y T : Finset W) : 0 ≤ ∏ v ∈ T, fctY G Y v :=
  prod_nonneg fun v _ => fctY_nn Y v

omit [Fintype W] in
private lemma candY_sum (Y : Finset W) (w : W) :
    ∑ z ∈ candY G Y w, fctY G Y z ≤ releaseC.{u} := by
  have hb := rC_nonneg.{u}
  calc
    _ ≤ ∑ _z ∈ candY G Y w, fctY G Y w := by
      apply sum_le_sum
      intro z hz
      apply div_le_div_of_nonneg_left hb (by positivity)
      have : ((nonnb G Y w).card : ℝ) ≤ (nonnb G Y z).card := by
        exact_mod_cast (mem_filter.mp hz).2
      linarith
    _ = (candY G Y w).card * fctY G Y w := by simp
    _ ≤ (nonnb G Y w).card * fctY G Y w := by
      apply mul_le_mul_of_nonneg_right _ (fctY_nn Y w)
      exact_mod_cast card_le_card (filter_subset _ _)
    _ ≤ _ := by
      unfold fctY
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

omit [Fintype W] in
private lemma extras_sumY (Y : Finset W) {w : W} {S : Finset W} (hs : S ⊆ candY G Y w) :
    ∑ T ∈ S.powerset, ∏ z ∈ T, fctY G Y z ≤ Real.exp releaseC.{u} := by
  rw [← prod_one_add]
  calc
    _ ≤ ∏ z ∈ S, Real.exp (fctY G Y z) := by
      apply prod_le_prod₀
      · exact fun z _ => add_nonneg zero_le_one (fctY_nn Y z)
      · intro z _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := (Real.exp_sum S (fctY G Y)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((sum_le_sum_of_subset_of_nonneg hs
      (fun z _ _ => fctY_nn Y z)).trans (candY_sum Y w))

omit [Fintype W] in
private lemma extras_hitY (Y : Finset W) (w v : W) :
    (∑ T ∈ (candY G Y w).powerset with v ∈ T, ∏ z ∈ T, fctY G Y z) ≤
      if v ∈ candY G Y w then fctY G Y v * Real.exp releaseC.{u} else 0 := by
  by_cases hv : v ∈ candY G Y w
  · rw [if_pos hv]
    have heq : ∑ T ∈ (candY G Y w).powerset with v ∈ T, ∏ z ∈ T, fctY G Y z =
        fctY G Y v * ∑ T ∈ ((candY G Y w).erase v).powerset, ∏ z ∈ T, fctY G Y z := by
      rw [mul_sum]
      symm
      apply sum_nbij (insert v)
      · intro T hT
        exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv
          ((mem_powerset.mp hT).trans (erase_subset _ _))), mem_insert_self _ _⟩
      · intro T hT U hU he
        have h₁ : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        have h₂ : v ∉ U := fun h => notMem_erase _ _ ((mem_powerset.mp hU) h)
        simpa [h₁, h₂] using congrArg (fun S : Finset W => S.erase v) he
      · intro T hT
        obtain ⟨ht, hv⟩ := mem_filter.mp hT
        refine ⟨T.erase v, mem_powerset.mpr ?_, insert_erase hv⟩
        exact erase_subset_erase _ (mem_powerset.mp ht)
      · intro T hT
        have ht : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        exact (prod_insert ht).symm
    rw [heq]
    exact mul_le_mul_of_nonneg_left (extras_sumY Y (erase_subset _ _)) (fctY_nn Y _)
  · rw [if_neg hv]
    have he : ((candY G Y w).powerset.filter fun T => v ∈ T) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      exact hv ((mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2)
    rw [he, sum_empty]

omit [Fintype W] in
/-- Deleted sets of a class meeting `V'` cost `C e^C` times the shadow of `V'`. -/
private lemma hitsY (Y : Finset W) (w : W) (V' : Finset W) :
    ∑ T ∈ (candY G Y w).powerset,
      (if (T ∩ V').Nonempty then ∏ z ∈ T, fctY G Y z else 0) ≤
      releaseC.{u} * Real.exp releaseC.{u} * Endpoint.Explore.shadow (nonnb G Y) V' w := by
  calc _ ≤ ∑ T ∈ (candY G Y w).powerset, ∑ v ∈ V',
          (if v ∈ T then ∏ z ∈ T, fctY G Y z else 0) :=
        sum_le_sum fun T _ => ind_le_sum V' T (prod_fctY_nn Y T)
    _ = ∑ v ∈ V', ∑ T ∈ (candY G Y w).powerset with v ∈ T, ∏ z ∈ T, fctY G Y z := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => (sum_filter _ _).symm
    _ ≤ ∑ v ∈ V', if v ∈ candY G Y w then fctY G Y v * Real.exp releaseC.{u} else 0 :=
        sum_le_sum fun v _ => extras_hitY Y w v
    _ = _ := by
        unfold Endpoint.Explore.shadow
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        unfold candY fctY
        by_cases h : v ∈ nonnb G Y w ∧ (nonnb G Y w).card ≤ (nonnb G Y v).card
        · rw [if_pos (mem_filter.mpr h), if_pos h]
          ring
        · rw [if_neg (fun h' => h (mem_filter.mp h')), if_neg h, mul_zero]


/-! ### The island graph and the retained support -/

omit [Fintype W] in
private lemma nonnb_sub (Y : Finset W) (w : W) : nonnb G Y w ⊆ Y := by
  unfold nonnb
  split_ifs
  · exact (filter_subset _ _).trans (erase_subset _ _)
  · exact empty_subset _

private lemma nondeg_island {Y : Finset W} {v : W} (hv : v ∈ Y) :
    nondeg (islandGraph G Y) v = (nonnb G Y v).card + (univ \ Y).card := by
  have key : ∀ w, w ∈ (islandGraph G Y).neighborFinset v ↔ (w ∈ Y ∧ G.Adj v w) := by
    intro w
    rw [SimpleGraph.mem_neighborFinset]
    show v ∈ Y ∧ w ∈ Y ∧ G.Adj v w ↔ _
    tauto
  have h : Endpoint.Release.nonneighbors (islandGraph G Y) v = nonnb G Y v ∪ (univ \ Y) := by
    ext w
    rw [Endpoint.Release.nonneighbors, mem_sdiff, mem_erase, key, mem_union, nonnb, if_pos hv,
      mem_filter, mem_erase, mem_sdiff]
    by_cases hw : w ∈ Y
    · simp only [hw, true_and, mem_univ, not_true_eq_false, and_false, or_false]
    · simp only [hw, false_and, not_false_eq_true, and_true, mem_univ, or_true, iff_true]
      exact fun h => hw (h ▸ hv)
  unfold nondeg
  rw [h, card_union_of_disjoint]
  rw [disjoint_left]
  intro w hw hw'
  exact (mem_sdiff.mp hw').2 (nonnb_sub Y v hw)

private lemma islandNondeg_eq {Y : Finset W} {v : W} (hv : v ∈ Y) :
    islandNondeg G Y v = (nonnb G Y v).card := by
  unfold islandNondeg nonnb
  rw [if_pos hv]
  have h1 := card_filter_add_card_filter_not (s := Y.erase v) (fun w => G.Adj v w)
  have h2 : (Y.erase v).filter (fun w => G.Adj v w) = G.neighborFinset v ∩ Y := by
    ext w
    simp only [mem_filter, mem_erase, mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, hw⟩, hadj⟩; exact ⟨hadj, hw⟩
    · rintro ⟨hadj, hw⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, hw⟩, hadj⟩
  rw [h2, card_erase_of_mem hv] at h1
  omega

private lemma islandFactor_eq {Y S : Finset W} (hS : S ⊆ Y) :
    islandFactor G Y releaseC.{u} S = ∏ v ∈ S, fctY G Y v :=
  prod_congr rfl fun v hv => by unfold fctY; rw [islandNondeg_eq (hS hv)]

private lemma rowKey_inj (H : SimpleGraph W) [DecidableRel H.Adj] {u v : W}
    (h : rowKey H u = rowKey H v) : u = v := by
  unfold rowKey at h
  have := congrArg (fun p => (ofLex p).2) h
  simpa using this

private lemma classMin_eq_of_sub (H : SimpleGraph W) [DecidableRel H.Adj] {A A' : Finset W}
    (hsub : A' ⊆ A) (h : A.Nonempty) (hm : classMin H A h ∈ A') (h' : A'.Nonempty) :
    classMin H A' h' = classMin H A h :=
  rowKey_inj H (le_antisymm (classMin_le (G := H) A' h' hm)
    (classMin_le (G := H) A h (hsub (classMin_mem (G := H) A' h'))))

private lemma mem_candY_of_class {Y A : Finset W} (hA : A ⊆ Y)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (h : A.Nonempty) {v : W} (hv : v ∈ A)
    (hne : v ≠ classMin (islandGraph G Y) A h) :
    v ∈ candY G Y (classMin (islandGraph G Y) A h) := by
  have hmA : classMin (islandGraph G Y) A h ∈ A := classMin_mem (G := islandGraph G Y) A h
  have hmY := hA hmA
  have hvY := hA hv
  have hle := classMin_le (G := islandGraph G Y) A h hv
  unfold rowKey at hle
  rw [Prod.Lex.toLex_le_toLex'] at hle
  have h1 := hle.1
  simp only at h1
  rw [nondeg_island hmY, nondeg_island hvY] at h1
  unfold candY
  refine mem_filter.mpr ⟨?_, by omega⟩
  unfold nonnb
  rw [if_pos hmY]
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hvY⟩, hind _ hmA v hv⟩

variable (G) in
/-- The candidates of the minimum of a (retained) class. -/
private def csY (Y R : Finset W) : Finset W :=
  if h : R.Nonempty then candY G Y (classMin (islandGraph G Y) R h) else ∅

variable (G) in
/-- The shadow at the minimum of a (retained) class. -/
private def shY (Y V' R : Finset W) : ℝ :=
  if h : R.Nonempty then Endpoint.Explore.shadow (nonnb G Y) V' (classMin (islandGraph G Y) R h)
  else 0

private lemma csY_sub (Y R : Finset W) : csY G Y R ⊆ Y := by
  unfold csY
  split_ifs
  · exact (filter_subset _ _).trans (nonnb_sub _ _)
  · exact empty_subset _

private lemma csY_E (Y R : Finset W) :
    ∑ T ∈ (csY G Y R).powerset, ∏ z ∈ T, fctY G Y z ≤ Real.exp releaseC.{u} := by
  unfold csY
  split_ifs
  · exact extras_sumY Y (Subset.refl _)
  · rw [powerset_empty, sum_singleton, prod_empty]
    exact Real.one_le_exp rC_nonneg

private lemma csY_H (Y V' R : Finset W) :
    ∑ T ∈ (csY G Y R).powerset, (if (T ∩ V').Nonempty then ∏ z ∈ T, fctY G Y z else 0) ≤
      releaseC.{u} * Real.exp releaseC.{u} * shY G Y V' R := by
  unfold csY shY
  split_ifs
  · exact hitsY Y _ V'
  · rw [powerset_empty, sum_singleton, empty_inter, mul_zero]
    simp

private lemma shY_sum (Y V' : Finset W) {V R : Finset W} (hR : R ⊆ V) :
    shY G Y V' R + shY G Y V' (V \ R) ≤ ∑ m ∈ V, Endpoint.Explore.shadow (nonnb G Y) V' m := by
  have hnn : ∀ m, 0 ≤ Endpoint.Explore.shadow (nonnb G Y) V' m :=
    fun m => Endpoint.Explore.shadow_nonneg _ _ _
  unfold shY
  split_ifs with h1 h2 h2
  · have m1 := classMin_mem (G := islandGraph G Y) R h1
    have m2 := classMin_mem (G := islandGraph G Y) (V \ R) h2
    have hne : classMin (islandGraph G Y) R h1 ≠ classMin (islandGraph G Y) (V \ R) h2 :=
      fun he => (mem_sdiff.mp m2).2 (he ▸ m1)
    have hsub : ({classMin (islandGraph G Y) R h1, classMin (islandGraph G Y) (V \ R) h2} :
        Finset W) ⊆ V := by
      intro x hx
      rcases mem_insert.mp hx with hx | hx
      · exact hx ▸ hR m1
      · exact (mem_singleton.mp hx) ▸ (mem_sdiff.mp m2).1
    calc _ = ∑ m ∈ ({classMin (islandGraph G Y) R h1,
          classMin (islandGraph G Y) (V \ R) h2} : Finset W),
          Endpoint.Explore.shadow (nonnb G Y) V' m := (sum_pair hne).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnn m
  · rw [add_zero]
    exact single_le_sum (fun m _ => hnn m) (hR (classMin_mem (G := islandGraph G Y) R h1))
  · rw [zero_add]
    exact single_le_sum (fun m _ => hnn m)
      (mem_sdiff.mp (classMin_mem (G := islandGraph G Y) (V \ R) h2)).1
  · rw [add_zero]
    exact sum_nonneg fun m _ => hnn m

/-- The structure of a support with retained rows `V`. -/
private lemma retained_facts {Y V : Finset W} {u : Finset W × Finset W}
    (hu : ValidSupp G Y u) (hV : rows (retained G Y u) = V) :
    u.2 ∩ V = V \ (u.1 ∩ V) ∧ u.1 \ V ⊆ csY G Y (u.1 ∩ V) ∧
      u.2 \ V ⊆ csY G Y (V \ (u.1 ∩ V)) ∧
      omega G Y u = (∏ v ∈ u.1 \ V, fctY G Y v) * (∏ v ∈ u.2 \ V, fctY G Y v) ∧
      V.card ≤ ksz u := by
  obtain ⟨hY1, hY2, hd, hi1, hi2⟩ := hu
  set H := islandGraph G Y
  have hR1 : retainedA H u.1 u.2 ⊆ u.1 := retainedA_subset (G := H) u.1 u.2
  have hR2 : retainedB H u.1 u.2 ⊆ u.2 := retainedB_subset (G := H) u.1 u.2
  have hV' : retainedA H u.1 u.2 ∪ retainedB H u.1 u.2 = V := hV
  have e1 : u.1 ∩ V = retainedA H u.1 u.2 := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv1, hvV⟩ := mem_inter.mp hv
      rw [← hV'] at hvV
      rcases mem_union.mp hvV with h | h
      · exact h
      · exact absurd (hR2 h) (disjoint_left.mp hd hv1)
    · intro hv
      exact mem_inter.mpr ⟨hR1 hv, hV' ▸ mem_union_left _ hv⟩
  have e2 : u.2 ∩ V = retainedB H u.1 u.2 := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv2, hvV⟩ := mem_inter.mp hv
      rw [← hV'] at hvV
      rcases mem_union.mp hvV with h | h
      · exact absurd (hR1 h) (disjoint_right.mp hd hv2)
      · exact h
    · intro hv
      exact mem_inter.mpr ⟨hR2 hv, hV' ▸ mem_union_right _ hv⟩
  have e3 : V \ (u.1 ∩ V) = u.2 ∩ V := by
    rw [e1, e2, ← hV', union_sdiff_left, sdiff_eq_self_of_disjoint]
    exact Disjoint.mono hR2 hR1 hd.symm
  refine ⟨e3.symm, ?_, ?_, ?_, ?_⟩
  · unfold csY
    split_ifs with h'
    · have h : u.1.Nonempty := h'.mono inter_subset_left
      have hm : classMin H u.1 h ∈ u.1 ∩ V := e1 ▸ minA_retained (G := H) u.2 h
      rw [classMin_eq_of_sub H inter_subset_left h hm h']
      intro v hv
      obtain ⟨hv1, hvV⟩ := mem_sdiff.mp hv
      exact mem_candY_of_class hY1 hi1 h hv1 (fun he => hvV (he ▸ (mem_inter.mp hm).2))
    · intro v hv
      exfalso
      have h : u.1.Nonempty := ⟨v, (mem_sdiff.mp hv).1⟩
      exact h' ⟨_, e1 ▸ minA_retained (G := H) u.2 h⟩
  · rw [e3]
    unfold csY
    split_ifs with h'
    · have h : u.2.Nonempty := h'.mono inter_subset_left
      have hm : classMin H u.2 h ∈ u.2 ∩ V := e2 ▸ minB_retained (G := H) u.1 h
      rw [classMin_eq_of_sub H inter_subset_left h hm h']
      intro v hv
      obtain ⟨hv2, hvV⟩ := mem_sdiff.mp hv
      exact mem_candY_of_class hY2 hi2 h hv2 (fun he => hvV (he ▸ (mem_inter.mp hm).2))
    · intro v hv
      exfalso
      have h : u.2.Nonempty := ⟨v, (mem_sdiff.mp hv).1⟩
      exact h' ⟨_, e2 ▸ minB_retained (G := H) u.1 h⟩
  · unfold omega
    have f1 : u.1 \ (retained G Y u).1 = u.1 \ V := by
      show u.1 \ retainedA H u.1 u.2 = u.1 \ V
      rw [← e1, sdiff_inter_self_left]
    have f2 : u.2 \ (retained G Y u).2 = u.2 \ V := by
      show u.2 \ retainedB H u.1 u.2 = u.2 \ V
      rw [← e2, sdiff_inter_self_left]
    rw [f1, f2, islandFactor_eq (sdiff_subset.trans hY1), islandFactor_eq (sdiff_subset.trans hY2)]
  · rw [← hV']
    unfold ksz
    exact (card_union_le _ _).trans (add_le_add (card_le_card hR1) (card_le_card hR2))


private lemma shY_nn (Y V' R : Finset W) : 0 ≤ shY G Y V' R := by
  unfold shY
  split_ifs
  · exact Endpoint.Explore.shadow_nonneg _ _ _
  · exact le_refl _

omit [Fintype W] in
private lemma inter_union_sdiff' (s t : Finset W) : s ∩ t ∪ s \ t = s := by
  ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto

/-- Compressed islands with retained rows `V`: the deleted users are candidates of the
class minima (`e^{2C}` in total), and hits on `V'` among them cost the shadow. -/
private lemma comp_sum (Y V V' : Finset W) {α : ℝ} (hα : 0 ≤ α)
    (Φ : Finset W × Finset W → ℝ)
    (hΦ : ∀ u, ValidSupp G Y u → rows (retained G Y u) = V →
      Φ u ≤ α + (if ((u.1 \ V) ∩ V').Nonempty then 1 else 0) +
        (if ((u.2 \ V) ∩ V').Nonempty then 1 else 0)) :
    ∑ u ∈ Y.powerset ×ˢ Y.powerset,
      (if ValidSupp G Y u ∧ rows (retained G Y u) = V then Φ u * omega G Y u / 2 ^ ksz u
        else 0) ≤
      Real.exp (2 * releaseC.{u}) *
        (α + releaseC.{u} * ∑ m ∈ V, Endpoint.Explore.shadow (nonnb G Y) V' m) := by
  have hC := rC_nonneg.{u}
  set C := releaseC.{u} with hCdef
  set σ := ∑ m ∈ V, Endpoint.Explore.shadow (nonnb G Y) V' m with hσ
  set eC := Real.exp C with heC
  have heC0 : 0 ≤ eC := (Real.exp_pos _).le
  have he2 : Real.exp (2 * C) = eC * eC := by rw [heC, ← Real.exp_add]; ring_nf
  let ind : Finset W → ℝ := fun T => if (T ∩ V').Nonempty then 1 else 0
  have hind : ∀ T, 0 ≤ ind T := fun T => by simp only [ind]; split_ifs <;> norm_num
  let p : Finset W → ℝ := fun T => ∏ v ∈ T, fctY G Y v
  have hp : ∀ T, 0 ≤ p T := fun T => prod_fctY_nn Y T
  let g : Finset W × (Finset W × Finset W) → ℝ := fun r =>
    if r.2.1 ⊆ csY G Y r.1 ∧ r.2.2 ⊆ csY G Y (V \ r.1) then
      p r.2.1 * p r.2.2 / 2 ^ V.card * (α + ind r.2.1 + ind r.2.2)
    else 0
  have hg : ∀ r, 0 ≤ g r := by
    intro r
    simp only [g]
    split_ifs
    · have := hind r.2.1; have := hind r.2.2; have := hp r.2.1; have := hp r.2.2
      positivity
    · exact le_refl _
  rw [← sum_filter]
  calc _ ≤ ∑ r ∈ V.powerset ×ˢ (Y.powerset ×ˢ Y.powerset), g r := by
        refine sum_le_of_injOn (fun u => (u.1 ∩ V, (u.1 \ V, u.2 \ V))) ?_ ?_ ?_
          (fun r _ => hg r)
        · intro u hu
          obtain ⟨hu, -⟩ := mem_filter.mp hu
          obtain ⟨h1, h2⟩ := mem_product.mp hu
          rw [mem_powerset] at h1 h2
          simp only [mem_product, mem_powerset]
          exact ⟨inter_subset_right, sdiff_subset.trans h1, sdiff_subset.trans h2⟩
        · intro u hu u' hu' he
          simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2, e3⟩ := he
          have f := (retained_facts (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2).1
          have f' := (retained_facts (mem_filter.mp hu').2.1 (mem_filter.mp hu').2.2).1
          have k1 : u.1 = u'.1 := by
            rw [← inter_union_sdiff' u.1 V, ← inter_union_sdiff' u'.1 V, e1, e2]
          have k2 : u.2 = u'.2 := by
            rw [← inter_union_sdiff' u.2 V, ← inter_union_sdiff' u'.2 V, f, f', e1, e3]
          exact Prod.ext k1 k2
        · intro u hu
          obtain ⟨hv, hV⟩ := (mem_filter.mp hu).2
          obtain ⟨-, f2, f3, f4, f5⟩ := retained_facts hv hV
          have hΦ' := hΦ u hv hV
          simp only [g]
          rw [if_pos ⟨f2, f3⟩, f4]
          have hP := mul_nonneg (hp (u.1 \ V)) (hp (u.2 \ V))
          have hB : 0 ≤ α + ind (u.1 \ V) + ind (u.2 \ V) := by
            have := hind (u.1 \ V); have := hind (u.2 \ V); linarith
          calc Φ u * (p (u.1 \ V) * p (u.2 \ V)) / 2 ^ ksz u
              ≤ (α + ind (u.1 \ V) + ind (u.2 \ V)) * (p (u.1 \ V) * p (u.2 \ V)) /
                  2 ^ ksz u :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΦ' hP) (by positivity)
            _ ≤ (α + ind (u.1 \ V) + ind (u.2 \ V)) * (p (u.1 \ V) * p (u.2 \ V)) /
                  2 ^ V.card :=
                div_le_div_of_nonneg_left (mul_nonneg hB hP) (by positivity)
                  (pow_le_pow_right₀ (by norm_num) f5)
            _ = _ := by ring
    _ = ∑ R ∈ V.powerset, ∑ T ∈ Y.powerset ×ˢ Y.powerset, g (R, T) := sum_product _ _ _
    _ ≤ ∑ _R ∈ V.powerset, Real.exp (2 * C) * (α + C * σ) / 2 ^ V.card := by
        refine sum_le_sum fun R hR => ?_
        have hRV := mem_powerset.mp hR
        set c1 := csY G Y R
        set c2 := csY G Y (V \ R)
        let F : Finset W × Finset W → ℝ := fun T =>
          p T.1 * p T.2 / 2 ^ V.card * (α + ind T.1 + ind T.2)
        let pi : Finset W → ℝ := fun T => if (T ∩ V').Nonempty then p T else 0
        have hpt : ∀ T1 T2, F (T1, T2) =
            (α * (p T1 * p T2) + pi T1 * p T2 + p T1 * pi T2) / 2 ^ V.card := by
          intro T1 T2
          simp only [F, pi, ind]
          split_ifs <;> ring
        have hE1 : ∑ T ∈ c1.powerset, p T ≤ eC := csY_E Y R
        have hE2 : ∑ T ∈ c2.powerset, p T ≤ eC := csY_E Y (V \ R)
        have hH1 : ∑ T ∈ c1.powerset, pi T ≤ C * eC * shY G Y V' R := csY_H Y V' R
        have hH2 : ∑ T ∈ c2.powerset, pi T ≤ C * eC * shY G Y V' (V \ R) := csY_H Y V' (V \ R)
        have hE1n : 0 ≤ ∑ T ∈ c1.powerset, p T := sum_nonneg fun T _ => hp T
        have hE2n : 0 ≤ ∑ T ∈ c2.powerset, p T := sum_nonneg fun T _ => hp T
        have hpi : ∀ T, 0 ≤ pi T := fun T => by simp only [pi]; split_ifs; exact hp T; exact le_refl _
        have hH2n : 0 ≤ ∑ T ∈ c2.powerset, pi T := sum_nonneg fun T _ => hpi T
        have hs := shY_sum (G := G) Y V' hRV
        have hs1 := shY_nn (G := G) Y V' R
        have hs2 := shY_nn (G := G) Y V' (V \ R)
        calc ∑ T ∈ Y.powerset ×ˢ Y.powerset, g (R, T)
            = ∑ T ∈ (Y.powerset ×ˢ Y.powerset).filter (fun T => T.1 ⊆ c1 ∧ T.2 ⊆ c2), F T := by
              rw [sum_filter]
          _ = ∑ T ∈ c1.powerset ×ˢ c2.powerset, F T := by
              congr 1
              ext T
              simp only [mem_filter, mem_product, mem_powerset]
              constructor
              · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                exact ⟨⟨h1.trans (csY_sub Y R), h2.trans (csY_sub Y (V \ R))⟩, h1, h2⟩
          _ = ∑ T1 ∈ c1.powerset, ∑ T2 ∈ c2.powerset, F (T1, T2) := sum_product _ _ _
          _ = (α * ((∑ T ∈ c1.powerset, p T) * (∑ T ∈ c2.powerset, p T)) +
                (∑ T ∈ c1.powerset, pi T) * (∑ T ∈ c2.powerset, p T) +
                (∑ T ∈ c1.powerset, p T) * (∑ T ∈ c2.powerset, pi T)) / 2 ^ V.card := by
              rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib,
                ← sum_add_distrib, sum_div]
              refine sum_congr rfl fun T1 _ => ?_
              rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
              exact sum_congr rfl fun T2 _ => hpt T1 T2
          _ ≤ Real.exp (2 * C) * (α + C * σ) / 2 ^ V.card := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have t1 : α * ((∑ T ∈ c1.powerset, p T) * (∑ T ∈ c2.powerset, p T)) ≤
                  α * (eC * eC) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hE1 hE2 hE2n heC0) hα
              have t2 : (∑ T ∈ c1.powerset, pi T) * (∑ T ∈ c2.powerset, p T) ≤
                  C * eC * shY G Y V' R * eC :=
                mul_le_mul hH1 hE2 hE2n (by positivity)
              have t3 : (∑ T ∈ c1.powerset, p T) * (∑ T ∈ c2.powerset, pi T) ≤
                  eC * (C * eC * shY G Y V' (V \ R)) :=
                mul_le_mul hE1 hH2 hH2n heC0
              have t4 : eC * eC * C * (shY G Y V' R + shY G Y V' (V \ R)) ≤ eC * eC * C * σ :=
                mul_le_mul_of_nonneg_left hs (by positivity)
              rw [he2]
              nlinarith
    _ = Real.exp (2 * C) * (α + C * σ) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        field_simp

/-- Plain islands with rows `V`: `2^{|V|}` labellings. -/
private lemma plain_sum (Y V : Finset W) {α : ℝ} (hα : 0 ≤ α) (Φ : Finset W × Finset W → ℝ)
    (hΦ : ∀ u, ValidSupp G Y u → rows u = V → Φ u ≤ α) :
    ∑ u ∈ Y.powerset ×ˢ Y.powerset,
      (if ValidSupp G Y u ∧ rows u = V then Φ u / 2 ^ ksz u else 0) ≤ α := by
  calc _ ≤ ∑ u ∈ Y.powerset ×ˢ Y.powerset,
        (if Disjoint u.1 u.2 then (if u.1 ∪ u.2 = V then α else 0) /
          2 ^ (u.1.card + u.2.card) else 0) := by
        refine sum_le_sum fun u _ => ?_
        by_cases h : ValidSupp G Y u ∧ rows u = V
        · have h2 : u.1 ∪ u.2 = V := h.2
          rw [if_pos h, if_pos h.1.2.2.1, if_pos h2]
          exact div_le_div_of_nonneg_right (hΦ u h.1 h.2) (by positivity)
        · rw [if_neg h]
          split_ifs <;> first | exact le_refl _ | positivity
    _ ≤ ∑ R ∈ Y.powerset, (if R = V then α else 0) :=
        label_sum Y (fun R => if R = V then α else 0) (fun R _ => by split_ifs <;> linarith)
    _ ≤ α := by
        rw [sum_ite_eq']
        split_ifs <;> linarith


/-! ### Flags -/

private lemma sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]
  linarith [sum_nonneg (fun x (_ : x ∈ s ∩ t) => hf x)]

private lemma flag_sum (q a b : ℕ) (f : Flag → ℝ) (hf : ∀ fl, 0 ≤ f fl) :
    ∑ fl ∈ flagSet q a b, f fl ≤ f Flag.plain + f Flag.comp +
      ∑ e ∈ donorPairs q a b, (f (Flag.pend e) + f (Flag.pendComp e) + f (Flag.repl e) +
        f (Flag.replComp e)) := by
  unfold flagSet
  have i1 : ∑ fl ∈ (donorPairs q a b).image Flag.pend, f fl =
      ∑ e ∈ donorPairs q a b, f (Flag.pend e) := sum_image fun x _ y _ h => Flag.pend.inj h
  have i2 : ∑ fl ∈ (donorPairs q a b).image Flag.pendComp, f fl =
      ∑ e ∈ donorPairs q a b, f (Flag.pendComp e) :=
    sum_image fun x _ y _ h => Flag.pendComp.inj h
  have i3 : ∑ fl ∈ (donorPairs q a b).image Flag.repl, f fl =
      ∑ e ∈ donorPairs q a b, f (Flag.repl e) := sum_image fun x _ y _ h => Flag.repl.inj h
  have i4 : ∑ fl ∈ (donorPairs q a b).image Flag.replComp, f fl =
      ∑ e ∈ donorPairs q a b, f (Flag.replComp e) :=
    sum_image fun x _ y _ h => Flag.replComp.inj h
  have i0 : ∑ fl ∈ ({Flag.plain, Flag.comp} : Finset Flag), f fl = f Flag.plain + f Flag.comp :=
    sum_pair (by intro h; cases h)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← i0, ← i1, ← i2, ← i3, ← i4]
  have u1 := sum_union_le' (({Flag.plain, Flag.comp} : Finset Flag) ∪
    (donorPairs q a b).image Flag.pend ∪ (donorPairs q a b).image Flag.pendComp ∪
    (donorPairs q a b).image Flag.repl) ((donorPairs q a b).image Flag.replComp) f hf
  have u2 := sum_union_le' (({Flag.plain, Flag.comp} : Finset Flag) ∪
    (donorPairs q a b).image Flag.pend ∪ (donorPairs q a b).image Flag.pendComp)
    ((donorPairs q a b).image Flag.repl) f hf
  have u3 := sum_union_le' (({Flag.plain, Flag.comp} : Finset Flag) ∪
    (donorPairs q a b).image Flag.pend) ((donorPairs q a b).image Flag.pendComp) f hf
  have u4 := sum_union_le' ({Flag.plain, Flag.comp} : Finset Flag)
    ((donorPairs q a b).image Flag.pend) f hf
  linarith

omit [Fintype W] [LinearOrder W] in
private lemma sum_factor (c : ℝ) (s : Finset (Finset W × Finset W))
    (P : Finset W × Finset W → Prop) [DecidablePred P] (Φ x : Finset W × Finset W → ℝ)
    (k : Finset W × Finset W → ℕ) :
    ∑ u ∈ s, (if P u then Φ u * (c * x u) / 2 ^ k u else 0) =
      c * ∑ u ∈ s, (if P u then Φ u * x u / 2 ^ k u else 0) := by
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

variable (G q) in
/-- The island part of the record weight (all flags), normalised by `2^{|u|}`. -/
private def gY (a b : ℕ) (Y : Finset W) (y : W → ℕ) (u : Finset W × Finset W) : ℝ :=
  if ValidSupp G Y u then (∑ fl ∈ flagSet q a b, islandF G q a b Y u y fl) / 2 ^ ksz u else 0

private lemma gY_nn (hq : 4 ≤ q) (a b : ℕ) (Y : Finset W) (y : W → ℕ) (u) :
    0 ≤ gY G q a b Y y u := by
  unfold gY
  split_ifs
  · exact div_nonneg (sum_nonneg fun fl _ => islandF_nn hq _ _ _ _ _ _) (by positivity)
  · exact le_refl _

/-- The island sum over all flags, for a weight `Φ` controlled on plain and compressed
readings. -/
private lemma island_sum (hq : 4 ≤ q) (a b : ℕ) (Y : Finset W) (y : W → ℕ) (V' : Finset W)
    (Φ : Finset W × Finset W → ℝ) (hΦ0 : ∀ u, 0 ≤ Φ u) {α0 : ℝ} (αe : ℕ × ℕ → ℝ)
    (hα0 : 0 ≤ α0) (hαe : ∀ e, 0 ≤ αe e)
    (h0 : ∀ u, ValidSupp G Y u → Φ u ≤ α0 +
      (if ((u.1 \ (vis a b y ∩ Y)) ∩ V').Nonempty then 1 else 0) +
      (if ((u.2 \ (vis a b y ∩ Y)) ∩ V').Nonempty then 1 else 0))
    (he : ∀ e u, ValidSupp G Y u → Φ u ≤ αe e +
      (if ((u.1 \ visPair Y e y) ∩ V').Nonempty then 1 else 0) +
      (if ((u.2 \ visPair Y e y) ∩ V').Nonempty then 1 else 0)) :
    ∑ u ∈ Y.powerset ×ˢ Y.powerset, Φ u * gY G q a b Y y u ≤
      α0 + Real.exp (2 * releaseC.{u}) * (α0 + releaseC.{u} *
          ∑ m ∈ vis a b y ∩ Y, Endpoint.Explore.shadow (nonnb G Y) V' m) +
        ∑ e ∈ donorPairs q a b, cv q * (α0 + Real.exp (2 * releaseC.{u}) * (α0 + releaseC.{u} *
          ∑ m ∈ vis a b y ∩ Y, Endpoint.Explore.shadow (nonnb G Y) V' m) + αe e +
          Real.exp (2 * releaseC.{u}) * (αe e + releaseC.{u} *
            ∑ m ∈ visPair Y e y, Endpoint.Explore.shadow (nonnb G Y) V' m)) := by
  have hcv := cv_nonneg hq
  set K := Real.exp (2 * releaseC.{u})
  have hK : 0 ≤ K := (Real.exp_pos _).le
  set s := Y.powerset ×ˢ Y.powerset
  let I : Flag → ℝ := fun fl => ∑ u ∈ s,
    (if ValidSupp G Y u then Φ u * islandF G q a b Y u y fl / 2 ^ ksz u else 0)
  have hI0 : ∀ fl, 0 ≤ I fl := fun fl => sum_nonneg fun u _ => by
    split_ifs
    · exact div_nonneg (mul_nonneg (hΦ0 u) (islandF_nn hq _ _ _ _ _ _)) (by positivity)
    · exact le_refl _
  have hswap : ∑ u ∈ s, Φ u * gY G q a b Y y u = ∑ fl ∈ flagSet q a b, I fl := by
    simp only [I]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    unfold gY
    split_ifs
    · rw [← mul_div_assoc, mul_sum, sum_div]
    · simp
  -- the two kernels
  have bP : ∀ (V : Finset W) (α : ℝ), 0 ≤ α →
      (∀ u, ValidSupp G Y u → rows u = V → Φ u ≤ α) →
      ∑ u ∈ s, (if ValidSupp G Y u then Φ u * (if rows u = V then 1 else 0) / 2 ^ ksz u
        else 0) ≤ α := by
    intro V α hα hΦ
    refine le_trans (le_of_eq ?_) (plain_sum Y V hα Φ hΦ)
    refine sum_congr rfl fun u _ => ?_
    by_cases h1 : ValidSupp G Y u
    · by_cases h2 : rows u = V
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero, zero_div]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  have bR : ∀ (V : Finset W) (α : ℝ), 0 ≤ α →
      (∀ u, ValidSupp G Y u → rows u = V → Φ u ≤ α) →
      ∑ u ∈ s, (if ValidSupp G Y u then
        Φ u * (if ksz u ≤ 127 ∧ rows u = V then 1 else 0) / 2 ^ ksz u else 0) ≤ α := by
    intro V α hα hΦ
    refine le_trans (sum_le_sum fun u _ => ?_) (bP V α hα hΦ)
    split_ifs <;> first
      | exact le_refl _
      | exact div_nonneg (mul_nonneg (hΦ0 u) zero_le_one) (by positivity)
      | (exfalso; tauto)
      | (rw [mul_zero, zero_div, mul_one]; exact div_nonneg (hΦ0 u) (by positivity))
  have bC : ∀ (V : Finset W) (α : ℝ), 0 ≤ α →
      (∀ u, ValidSupp G Y u → Φ u ≤ α + (if ((u.1 \ V) ∩ V').Nonempty then 1 else 0) +
        (if ((u.2 \ V) ∩ V').Nonempty then 1 else 0)) →
      ∑ u ∈ s, (if ValidSupp G Y u then Φ u *
        (if 127 < ksz u ∧ rows (retained G Y u) = V then omega G Y u else 0) / 2 ^ ksz u
        else 0) ≤ K * (α + releaseC.{u} * ∑ m ∈ V, Endpoint.Explore.shadow (nonnb G Y) V' m) := by
    intro V α hα hΦ
    refine le_trans (sum_le_sum fun u _ => ?_) (comp_sum Y V V' hα Φ (fun u hu _ => hΦ u hu))
    have hw := div_nonneg (mul_nonneg (hΦ0 u) (omega_nn (G := G) Y u))
      (by positivity : (0 : ℝ) ≤ 2 ^ ksz u)
    split_ifs <;> first
      | exact le_refl _
      | exact hw
      | (exfalso; tauto)
      | (rw [mul_zero, zero_div]; exact hw)
      | (rw [mul_zero, zero_div])
  -- plain readings only see `α`
  have hplain : ∀ (V : Finset W) (α : ℝ),
      (∀ u, ValidSupp G Y u → Φ u ≤ α + (if ((u.1 \ V) ∩ V').Nonempty then 1 else 0) +
        (if ((u.2 \ V) ∩ V').Nonempty then 1 else 0)) →
      ∀ u, ValidSupp G Y u → rows u = V → Φ u ≤ α := by
    intro V α hΦ u hu hr
    have h := hΦ u hu
    have hr' : u.1 ∪ u.2 = V := hr
    have e1 : (u.1 \ V) ∩ V' = ∅ := by
      rw [← hr', sdiff_eq_empty_iff_subset.mpr (subset_union_left), empty_inter]
    have e2 : (u.2 \ V) ∩ V' = ∅ := by
      rw [← hr', sdiff_eq_empty_iff_subset.mpr (subset_union_right), empty_inter]
    rw [e1, e2] at h
    simpa using h
  set V0 := vis a b y ∩ Y
  have Ipl : I Flag.plain ≤ α0 := bP V0 α0 hα0 (hplain V0 α0 h0)
  have Icp : I Flag.comp ≤ K * (α0 + releaseC.{u} *
      ∑ m ∈ V0, Endpoint.Explore.shadow (nonnb G Y) V' m) := bC V0 α0 hα0 h0
  have Ipe : ∀ e, I (Flag.pend e) ≤ cv q * α0 := by
    intro e
    simp only [I, islandF]
    rw [sum_factor]
    exact mul_le_mul_of_nonneg_left (bP V0 α0 hα0 (hplain V0 α0 h0)) hcv
  have Ipc : ∀ e, I (Flag.pendComp e) ≤ cv q * (K * (α0 + releaseC.{u} *
      ∑ m ∈ V0, Endpoint.Explore.shadow (nonnb G Y) V' m)) := by
    intro e
    simp only [I, islandF]
    rw [sum_factor]
    exact mul_le_mul_of_nonneg_left (bC V0 α0 hα0 h0) hcv
  have Ire : ∀ e, I (Flag.repl e) ≤ cv q * αe e := by
    intro e
    simp only [I, islandF]
    rw [sum_factor]
    exact mul_le_mul_of_nonneg_left
      (bR (visPair Y e y) (αe e) (hαe e) (hplain _ _ (he e))) hcv
  have Irc : ∀ e, I (Flag.replComp e) ≤ cv q * (K * (αe e + releaseC.{u} *
      ∑ m ∈ visPair Y e y, Endpoint.Explore.shadow (nonnb G Y) V' m)) := by
    intro e
    simp only [I, islandF]
    rw [sum_factor]
    exact mul_le_mul_of_nonneg_left (bC (visPair Y e y) (αe e) (hαe e) (he e)) hcv
  rw [hswap]
  refine (flag_sum q a b I hI0).trans ?_
  refine add_le_add (add_le_add Ipl Icp) (sum_le_sum fun e _ => ?_)
  have := Ipe e; have := Ipc e; have := Ire e; have := Irc e
  nlinarith


/-! ### Satellites -/

/-- The satellite reading as a function of the rows. -/
private def satφ (A a b : ℕ) (S : Finset W) (y : W → ℕ) (R : Finset W) : ℝ :=
  if vis a b y ∩ S ⊆ R then (2 / (A : ℝ)) ^ ((R ∩ S) \ vis a b y).card else 0

private lemma satφ_nn (A a b : ℕ) (S : Finset W) (y : W → ℕ) (R : Finset W) :
    0 ≤ satφ A a b S y R := by
  unfold satφ; split_ifs <;> positivity

private lemma satφ_total (A a b : ℕ) (S : Finset W) (y : W → ℕ) :
    ∑ R ∈ S.powerset, satφ A a b S y R ≤ Real.exp (2 / (A : ℝ) * S.card) := by
  have hx : (0 : ℝ) ≤ 2 / (A : ℝ) := by positivity
  unfold satφ
  rw [← sum_filter]
  calc _ ≤ ∑ T ∈ (S \ vis a b y).powerset, (2 / (A : ℝ)) ^ T.card := by
        refine sum_le_of_injOn (fun R => (R ∩ S) \ vis a b y) ?_ ?_ ?_ (fun T _ => by positivity)
        · intro R _
          rw [mem_powerset]
          exact sdiff_subset_sdiff inter_subset_right (Subset.refl _)
        · intro R hR R' hR' he
          obtain ⟨hR1, hR2⟩ := mem_filter.mp hR
          obtain ⟨hR1', hR2'⟩ := mem_filter.mp hR'
          rw [mem_powerset] at hR1 hR1'
          have key : ∀ R R' : Finset W, R ⊆ S → vis a b y ∩ S ⊆ R' →
              (R ∩ S) \ vis a b y = (R' ∩ S) \ vis a b y → R ⊆ R' := by
            intro R R' hRS hR' he v hv
            by_cases hvv : v ∈ vis a b y
            · exact hR' (mem_inter.mpr ⟨hvv, hRS hv⟩)
            · have : v ∈ (R ∩ S) \ vis a b y := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv, hRS hv⟩, hvv⟩
              rw [he] at this
              exact (mem_inter.mp (mem_sdiff.mp this).1).1
          exact Subset.antisymm (key R R' hR1 hR2' he) (key R' R hR1' hR2 he.symm)
        · intro R _
          exact le_refl _
    _ ≤ Real.exp (2 / (A : ℝ) * (S \ vis a b y).card) :=
        Endpoint.External.Reconstruction.subset_sum_le _ hx
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hx
        exact_mod_cast card_le_card sdiff_subset

private lemma satφ_hit (A a b : ℕ) (S : Finset W) (y : W → ℕ) {v : W}
    (hv : v ∉ vis a b y) :
    ∑ R ∈ S.powerset, (if v ∈ R then satφ A a b S y R else 0) ≤
      2 / (A : ℝ) * ∑ R ∈ S.powerset, satφ A a b S y R := by
  have hx : (0 : ℝ) ≤ 2 / (A : ℝ) := by positivity
  rw [← sum_filter, mul_sum]
  refine sum_le_of_injOn (fun R => R.erase v) ?_ ?_ ?_
    (fun R _ => mul_nonneg hx (satφ_nn _ _ _ _ _ _))
  · intro R hR
    rw [mem_powerset]
    exact (erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp hR).1)
  · intro R hR R' hR' he
    have h1 := (mem_filter.mp hR).2
    have h2 := (mem_filter.mp hR').2
    have he' : R.erase v = R'.erase v := he
    rw [← insert_erase h1, ← insert_erase h2, he']
  · intro R hR
    obtain ⟨hRS, hvR⟩ := mem_filter.mp hR
    rw [mem_powerset] at hRS
    show satφ A a b S y R ≤ 2 / (A : ℝ) * satφ A a b S y (R.erase v)
    unfold satφ
    have hc : vis a b y ∩ S ⊆ R ↔ vis a b y ∩ S ⊆ R.erase v := by
      constructor
      · intro h w hw
        exact mem_erase.mpr ⟨fun he => hv (he ▸ (mem_inter.mp hw).1), h hw⟩
      · intro h
        exact h.trans (erase_subset _ _)
    by_cases h : vis a b y ∩ S ⊆ R
    · rw [if_pos h, if_pos (hc.mp h)]
      have hmem : v ∈ (R ∩ S) \ vis a b y := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvR, hRS hvR⟩, hv⟩
      have he : (R.erase v ∩ S) \ vis a b y = ((R ∩ S) \ vis a b y).erase v := by
        ext w
        simp only [mem_sdiff, mem_inter, mem_erase]
        tauto
      rw [he, card_erase_of_mem hmem, ← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨v, hmem⟩)]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h')), mul_zero]

/-! ### Donor pairs -/

private lemma donorPairs_card {a b : ℕ} (hq : 4 ≤ q) (ha : a < q) (hb : b < q) (hab : a ≠ b) :
    ((donorPairs q a b).card : ℝ) ≤ ((q : ℝ) - 2) * ((q : ℝ) - 3) := by
  have he : donorPairs q a b = (range q \ {a, b}).offDiag := by
    ext e
    simp only [donorPairs, mem_filter, mem_product, mem_offDiag]
    tauto
  have hs : (range q \ {a, b}).card = q - 2 := by
    rw [card_sdiff_of_subset, card_range, card_pair hab]
    intro c hc
    rcases mem_insert.mp hc with h | h
    · exact mem_range.mpr (h ▸ ha)
    · exact mem_range.mpr ((mem_singleton.mp h) ▸ hb)
  rw [he, offDiag_card, hs]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have h1 : m + 3 - 2 = m + 1 := by omega
  have h2 : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega
  rw [h1, h2]
  push_cast
  ring_nf
  exact le_refl _

private lemma cv_card {a b : ℕ} (hq : 4 ≤ q) (ha : a < q) (hb : b < q) (hab : a ≠ b) :
    ((donorPairs q a b).card : ℝ) * cv q ≤ 8 * Real.exp (1 / 4) := by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < ((q : ℝ) - 2) * ((q : ℝ) - 3) := by nlinarith
  calc ((donorPairs q a b).card : ℝ) * cv q ≤ ((q : ℝ) - 2) * ((q : ℝ) - 3) * cv q :=
        mul_le_mul_of_nonneg_right (donorPairs_card hq ha hb hab) (cv_nonneg hq)
    _ = Real.exp (1 / 4) * 8 * (((q : ℝ) - 2) * ((q : ℝ) - 3) / (((q : ℝ) - 2) * ((q : ℝ) - 3))) := by
        unfold cv; ring
    _ = 8 * Real.exp (1 / 4) := by rw [div_self hpos.ne']; ring

omit [Fintype W] [LinearOrder W] in
private lemma donor_count (y : W → ℕ) (U : Finset W) (F : W → ℝ) (hF : ∀ v, 0 ≤ F v)
    (a b : ℕ) :
    ∑ e ∈ donorPairs q a b, ∑ v ∈ U, (if y v = e.1 ∨ y v = e.2 then F v else 0) ≤
      2 * q * ∑ v ∈ U, F v := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : (donorPairs q a b).filter (fun e => y v = e.1 ∨ y v = e.2) ⊆
      ({y v} ×ˢ range q) ∪ (range q ×ˢ {y v}) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [donorPairs, mem_filter, mem_product, mem_sdiff] at he1
    rcases he2 with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h.symm, he1.1.2.1⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨he1.1.1.1, mem_singleton.mpr h.symm⟩)
  have hc : (((donorPairs q a b).filter (fun e => y v = e.1 ∨ y v = e.2)).card : ℝ) ≤ 2 * q := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, card_product, card_singleton, card_range] at h1
    have h2 : (((donorPairs q a b).filter (fun e => y v = e.1 ∨ y v = e.2)).card : ℝ) ≤
        ((1 * q + q * 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  calc _ ≤ 2 * (q : ℝ) * F v := mul_le_mul_of_nonneg_right hc (hF v)
    _ = _ := by ring


/-! ### Splitting a superblock record into island and satellites -/

omit [Fintype W] in
private lemma card_split {Y S T : Finset W} (hd : Disjoint Y S) (hT : T ⊆ Y ∪ S) :
    T.card = (T ∩ Y).card + (T ∩ S).card := by
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd),
    ← inter_union_distrib_left, inter_eq_left.mpr hT]

/-- The satellite part of a record, normalised by `2^{|w|}`. -/
private def hSat (A a b : ℕ) (S : Finset W) (y : W → ℕ) (w : Finset W × Finset W) : ℝ :=
  if Disjoint w.1 w.2 then satW A a b S w y / 2 ^ ksz w else 0

private lemma hSat_nn (A a b : ℕ) (S : Finset W) (y : W → ℕ) (w : Finset W × Finset W) :
    0 ≤ hSat A a b S y w := by
  unfold hSat
  split_ifs
  · exact div_nonneg (satW_nn _ _ _ _ _ _) (by positivity)
  · exact le_refl _

private lemma lam_nn (E : Explorer G q) : 0 ≤ E.lam := by
  unfold Explorer.lam
  have := E.F.ηpos
  have := E.F.χpos
  positivity

private lemma factor_sum (hq : 4 ≤ q) (i : Fin E.F.N) (af : ℝ)
    (Φ ΦY ΦS : Finset W × Finset W → ℝ) (hΦY : ∀ u, 0 ≤ ΦY u) (hΦS : ∀ w, 0 ≤ ΦS w)
    (hΦ : ∀ z : Finset W × Finset W, z.1 ⊆ E.sb i → z.2 ⊆ E.sb i →
      Φ z ≤ ΦY (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) + ΦS (z.1 ∩ E.sat i, z.2 ∩ E.sat i)) :
    ∑ z ∈ supps E (Sum.inl i), Φ z * psi E A y af (Sum.inl i) z ≤
      ((∑ u ∈ (E.F.Y i).powerset ×ˢ (E.F.Y i).powerset, ΦY u * gY G q E.a E.b (E.F.Y i) y u) *
          (∑ w ∈ (E.sat i).powerset ×ˢ (E.sat i).powerset, hSat A E.a E.b (E.sat i) y w) +
        (∑ u ∈ (E.F.Y i).powerset ×ˢ (E.F.Y i).powerset, gY G q E.a E.b (E.F.Y i) y u) *
          (∑ w ∈ (E.sat i).powerset ×ˢ (E.sat i).powerset,
            ΦS w * hSat A E.a E.b (E.sat i) y w)) / C5 E af := by
  set Y := E.F.Y i with hYdef
  set S := E.sat i with hSdef
  have hYS : Disjoint Y S :=
    Disjoint.mono_right ((filter_subset _ _).trans (filter_subset _ _)) (E.F.singles i)
  have hsb : E.sb i = Y ∪ S := rfl
  have hC5 := C5_pos (E := E) af
  let gg : (Finset W × Finset W) × (Finset W × Finset W) → ℝ := fun r =>
    (ΦY r.1 + ΦS r.2) * gY G q E.a E.b Y y r.1 * hSat A E.a E.b S y r.2 / C5 E af
  have hgg : ∀ r, 0 ≤ gg r := fun r => by
    have := hΦY r.1; have := hΦS r.2
    have := gY_nn (G := G) hq E.a E.b Y y r.1
    have := hSat_nn A E.a E.b S y r.2
    simp only [gg]
    positivity
  have hpsi0 : ∀ z, 0 ≤ psi E A y af (Sum.inl i) z := fun z =>
    div_nonneg (sum_nonneg fun fl _ => rawF_nonneg hq _ z fl) (by positivity)
  calc _ ≤ ∑ r ∈ (Y.powerset ×ˢ Y.powerset) ×ˢ (S.powerset ×ˢ S.powerset), gg r := by
        refine sum_le_of_injOn (fun z => ((z.1 ∩ Y, z.2 ∩ Y), (z.1 ∩ S, z.2 ∩ S))) ?_ ?_ ?_
          (fun r _ => hgg r)
        · intro z _
          simp only [mem_product, mem_powerset]
          exact ⟨⟨inter_subset_right, inter_subset_right⟩, inter_subset_right, inter_subset_right⟩
        · intro z hz z' hz' he
          simp only [Prod.mk.injEq] at he
          obtain ⟨⟨e1, e2⟩, e3, e4⟩ := he
          have hz1 : z.1 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz).1
          have hz2 : z.2 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz).2
          have hz1' : z'.1 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz').1
          have hz2' : z'.2 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz').2
          have k : ∀ T : Finset W, T ⊆ Y ∪ S → T = (T ∩ Y) ∪ (T ∩ S) := by
            intro T hT
            rw [← inter_union_distrib_left, inter_eq_left.mpr hT]
          exact Prod.ext (by rw [k z.1 hz1, k z'.1 hz1', e1, e3])
            (by rw [k z.2 hz2, k z'.2 hz2', e2, e4])
        · intro z hz
          have hz1 : z.1 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz).1
          have hz2 : z.2 ⊆ Y ∪ S := mem_powerset.mp (mem_product.mp hz).2
          by_cases hv : ValidSupp G (E.sb i) z
          · obtain ⟨-, -, hd, hi1, hi2⟩ := hv
            have hvY : ValidSupp G Y (z.1 ∩ Y, z.2 ∩ Y) :=
              ⟨inter_subset_right, inter_subset_right,
                Disjoint.mono inter_subset_left inter_subset_left hd,
                fun u hu v hv' => hi1 u (mem_inter.mp hu).1 v (mem_inter.mp hv').1,
                fun u hu v hv' => hi2 u (mem_inter.mp hu).1 v (mem_inter.mp hv').1⟩
            have hdS : Disjoint (z.1 ∩ S) (z.2 ∩ S) :=
              Disjoint.mono inter_subset_left inter_subset_left hd
            have hsat : satW A E.a E.b S z y = satW A E.a E.b S (z.1 ∩ S, z.2 ∩ S) y := by
              unfold satW
              have hr : rows (z.1 ∩ S, z.2 ∩ S) = rows z ∩ S :=
                (union_inter_distrib_right _ _ _).symm
              rw [hr, inter_assoc, inter_self]
              have hc : vis E.a E.b y ∩ S ⊆ rows z ↔ vis E.a E.b y ∩ S ⊆ rows z ∩ S :=
                ⟨fun h => subset_inter h inter_subset_right, fun h => h.trans inter_subset_left⟩
              by_cases h : vis E.a E.b y ∩ S ⊆ rows z
              · rw [if_pos h, if_pos (hc.mp h)]
              · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
            have hk : ksz z = ksz (z.1 ∩ Y, z.2 ∩ Y) + ksz (z.1 ∩ S, z.2 ∩ S) := by
              unfold ksz
              rw [card_split hYS hz1, card_split hYS hz2]
              ring
            have hpsi : psi E A y af (Sum.inl i) z =
                gY G q E.a E.b Y y (z.1 ∩ Y, z.2 ∩ Y) *
                  hSat A E.a E.b S y (z.1 ∩ S, z.2 ∩ S) / C5 E af := by
              have hv' : ValidSupp G (E.sb i) z :=
                ⟨mem_powerset.mp (mem_product.mp hz).1, mem_powerset.mp (mem_product.mp hz).2,
                  hd, hi1, hi2⟩
              unfold psi gY hSat
              rw [if_pos hvY, if_pos hdS]
              simp only [rawF, if_pos hv']
              rw [← sum_mul, hsat, hk, pow_add]
              field_simp
              exact mul_comm _ _
            calc Φ z * psi E A y af (Sum.inl i) z
                ≤ (ΦY (z.1 ∩ Y, z.2 ∩ Y) + ΦS (z.1 ∩ S, z.2 ∩ S)) *
                    psi E A y af (Sum.inl i) z :=
                  mul_le_mul_of_nonneg_right (hΦ z hz1 hz2) (hpsi0 z)
              _ = _ := by rw [hpsi]; simp only [gg]; ring
          · have h0 : psi E A y af (Sum.inl i) z = 0 := by
              unfold psi
              simp only [rawF, if_neg hv, sum_const_zero, zero_div]
            rw [h0, mul_zero]
            exact hgg _
    _ = _ := by
        rw [sum_product, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_div]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun w _ => ?_
        simp only [gg]
        ring


/-! ### The four estimates -/

omit [Fintype W] in
private lemma shadow_empty (N : W → Finset W) (m : W) : Endpoint.Explore.shadow N ∅ m = 0 := by
  unfold Endpoint.Explore.shadow; rw [sum_empty]

private lemma island_total (hq : 4 ≤ q) {a b : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b)
    (Y : Finset W) (y : W → ℕ) :
    ∑ u ∈ Y.powerset ×ˢ Y.powerset, gY G q a b Y y u ≤
      (1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4)) := by
  have h := island_sum (G := G) hq a b Y y ∅ (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1)
    zero_le_one (fun _ => zero_le_one) (fun u _ => by simp) (fun e u _ => by simp)
  simp only [one_mul, shadow_empty, sum_const_zero, mul_zero, add_zero, mul_one] at h
  rw [sum_const, nsmul_eq_mul] at h
  have hc := cv_card hq ha hb hab
  have hK : 0 ≤ Real.exp (2 * releaseC.{u}) := (Real.exp_pos _).le
  have t := mul_le_mul_of_nonneg_right hc
    (by positivity : (0 : ℝ) ≤ 1 + Real.exp (2 * releaseC.{u}) + 1 + Real.exp (2 * releaseC.{u}))
  nlinarith

private lemma sat_total (A a b : ℕ) (S : Finset W) (y : W → ℕ) :
    ∑ w ∈ S.powerset ×ˢ S.powerset, hSat A a b S y w ≤ Real.exp (2 / (A : ℝ) * S.card) :=
  (label_sum S (satφ A a b S y) (fun R _ => satφ_nn _ _ _ _ _ R)).trans (satφ_total A a b S y)

private lemma sat_hits (A a b : ℕ) (S : Finset W) (y : W → ℕ) (V' : Finset W)
    (hvis : Disjoint V' (vis a b y)) :
    ∑ w ∈ S.powerset ×ˢ S.powerset,
      (if (rows w ∩ V').Nonempty then 1 else 0) * hSat A a b S y w ≤
      V'.card * (2 / (A : ℝ) * Real.exp (2 / (A : ℝ) * S.card)) := by
  have hx : (0:ℝ) ≤ 2 / (A : ℝ) := by positivity
  calc _ ≤ ∑ R ∈ S.powerset, (if (R ∩ V').Nonempty then satφ A a b S y R else 0) := by
        refine le_trans (le_of_eq ?_) (label_sum S
          (fun R => if (R ∩ V').Nonempty then satφ A a b S y R else 0)
          (fun R _ => by split_ifs; exact satφ_nn _ _ _ _ _ _; exact le_refl _))
        refine sum_congr rfl fun w _ => ?_
        have e1 : hSat A a b S y w = if Disjoint w.1 w.2 then
            satφ A a b S y (w.1 ∪ w.2) / 2 ^ (w.1.card + w.2.card) else 0 := rfl
        rw [e1]
        by_cases hd : Disjoint w.1 w.2
        · rw [if_pos hd, if_pos hd]
          by_cases hn : (rows w ∩ V').Nonempty
          · rw [if_pos hn, if_pos (show ((w.1 ∪ w.2) ∩ V').Nonempty from hn), one_mul]
          · rw [if_neg hn, if_neg (show ¬((w.1 ∪ w.2) ∩ V').Nonempty from hn), zero_mul,
              zero_div]
        · rw [if_neg hd, if_neg hd, mul_zero]
    _ ≤ ∑ R ∈ S.powerset, ∑ v ∈ V', (if v ∈ R then satφ A a b S y R else 0) :=
        sum_le_sum fun R _ => ind_le_sum V' R (satφ_nn _ _ _ _ _ R)
    _ = ∑ v ∈ V', ∑ R ∈ S.powerset, (if v ∈ R then satφ A a b S y R else 0) := sum_comm
    _ ≤ ∑ _v ∈ V', 2 / (A : ℝ) * Real.exp (2 / (A : ℝ) * S.card) := by
        refine sum_le_sum fun v hv => ?_
        refine (satφ_hit A a b S y (disjoint_left.mp hvis hv)).trans ?_
        exact mul_le_mul_of_nonneg_left (satφ_total A a b S y) hx
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype W] in
private lemma hit_split (V V' : Finset W) (u : Finset W × Finset W) :
    (if (rows u ∩ V').Nonempty then (1 : ℝ) else 0) ≤ ((V ∩ V').card : ℝ) +
      (if ((u.1 \ V) ∩ V').Nonempty then 1 else 0) +
      (if ((u.2 \ V) ∩ V').Nonempty then 1 else 0) := by
  have h1 : (0 : ℝ) ≤ if ((u.1 \ V) ∩ V').Nonempty then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if ((u.2 \ V) ∩ V').Nonempty then 1 else 0 := by split_ifs <;> norm_num
  have h3 : (0 : ℝ) ≤ ((V ∩ V').card : ℝ) := Nat.cast_nonneg _
  by_cases h : (rows u ∩ V').Nonempty
  · obtain ⟨v, hv⟩ := h
    rw [if_pos ⟨v, hv⟩]
    obtain ⟨hvr, hvV'⟩ := mem_inter.mp hv
    by_cases hvV : v ∈ V
    · have : (1 : ℝ) ≤ (V ∩ V').card := by
        exact_mod_cast card_pos.mpr ⟨v, mem_inter.mpr ⟨hvV, hvV'⟩⟩
      linarith
    · rcases mem_union.mp hvr with hv1 | hv2
      · rw [if_pos (show ((u.1 \ V) ∩ V').Nonempty from
          ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv1, hvV⟩, hvV'⟩⟩)]
        linarith
      · rw [if_pos (show ((u.2 \ V) ∩ V').Nonempty from
          ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv2, hvV⟩, hvV'⟩⟩)]
        linarith
  · rw [if_neg h]
    linarith

private lemma island_hits (hq : 4 ≤ q) {a b : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b)
    (Y : Finset W) (y : W → ℕ) (V' : Finset W) (hvis : Disjoint V' (vis a b y)) :
    ∑ u ∈ Y.powerset ×ˢ Y.powerset,
      (if (rows u ∩ V').Nonempty then 1 else 0) * gY G q a b Y y u ≤
      Real.exp (2 * releaseC.{u}) * releaseC.{u} *
          (∑ m ∈ vis a b y ∩ Y, Endpoint.Explore.shadow (nonnb G Y) V' m) *
          (1 + 8 * Real.exp (1 / 4)) +
        cv q * (2 * q) * ((1 + Real.exp (2 * releaseC.{u})) * (1 + releaseC.{u})) * V'.card := by
  have hC := rC_nonneg.{u}
  set C := releaseC.{u}
  set K := Real.exp (2 * C)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hcv := cv_nonneg hq
  set σ0 := ∑ m ∈ vis a b y ∩ Y, Endpoint.Explore.shadow (nonnb G Y) V' m
  have hσ0 : 0 ≤ σ0 := sum_nonneg fun m _ => Endpoint.Explore.shadow_nonneg _ _ _
  let αe : ℕ × ℕ → ℝ := fun e => ((visPair Y e y ∩ V').card : ℝ)
  let σe : ℕ × ℕ → ℝ := fun e =>
    ∑ m ∈ visPair Y e y, Endpoint.Explore.shadow (nonnb G Y) V' m
  have h00 : ((vis a b y ∩ Y) ∩ V').card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro v hv
    exact disjoint_left.mp hvis (mem_inter.mp hv).2 (mem_inter.mp (mem_inter.mp hv).1).1
  have h := island_sum (G := G) hq a b Y y V' (fun u => if (rows u ∩ V').Nonempty then 1 else 0)
    (fun u => by split_ifs <;> norm_num) αe le_rfl (fun e => Nat.cast_nonneg _)
    (fun u _ => by have := hit_split (vis a b y ∩ Y) V' u; rw [h00] at this; simpa using this)
    (fun e u _ => hit_split (visPair Y e y) V' u)
  have hterm : ∀ e, cv q * (0 + K * (0 + C * σ0) + αe e + K * (αe e + C * σe e)) =
      cv q * (K * C * σ0) + cv q * (1 + K) * αe e + cv q * K * C * σe e := fun e => by ring
  rw [sum_congr rfl (fun e _ => hterm e), sum_add_distrib, sum_add_distrib, sum_const,
    ← mul_sum, ← mul_sum, nsmul_eq_mul] at h
  have hS1 : ∑ e ∈ donorPairs q a b, αe e ≤ 2 * q * V'.card := by
    calc ∑ e ∈ donorPairs q a b, αe e
        ≤ ∑ e ∈ donorPairs q a b, ∑ v ∈ V', (if y v = e.1 ∨ y v = e.2 then (1 : ℝ) else 0) := by
          refine sum_le_sum fun e _ => ?_
          simp only [αe]
          rw [← natCast_card_filter]
          exact_mod_cast card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2,
            (mem_filter.mp (mem_inter.mp hv).1).2⟩
      _ ≤ 2 * q * ∑ v ∈ V', (1 : ℝ) := donor_count y V' (fun _ => 1) (fun _ => zero_le_one) a b
      _ = 2 * q * V'.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hS2 : ∑ e ∈ donorPairs q a b, σe e ≤ 2 * q * V'.card := by
    calc ∑ e ∈ donorPairs q a b, σe e
        = ∑ e ∈ donorPairs q a b, ∑ m ∈ Y, (if y m = e.1 ∨ y m = e.2 then
            Endpoint.Explore.shadow (nonnb G Y) V' m else 0) := by
          refine sum_congr rfl fun e _ => ?_
          simp only [σe, visPair]
          rw [sum_filter]
      _ ≤ 2 * q * ∑ m ∈ Y, Endpoint.Explore.shadow (nonnb G Y) V' m :=
          donor_count y Y _ (fun m => Endpoint.Explore.shadow_nonneg _ _ _) a b
      _ ≤ 2 * q * V'.card := mul_le_mul_of_nonneg_left
          (Endpoint.External.Discovery.Explorer.coef_sum (G := G) Y V') (by positivity)
  have t1 := mul_le_mul_of_nonneg_right (cv_card hq ha hb hab)
    (by positivity : (0 : ℝ) ≤ K * C * σ0)
  have t2 := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ cv q * (1 + K))
  have t3 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ cv q * K * C)
  have t4 : 0 ≤ cv q * (2 * q) * C * V'.card := by positivity
  simp only [zero_add] at h
  nlinarith

/-- `c_v · 2q ≤ 48 e^{1/4} / q` for `q ≥ 8`. -/
private lemma cv_q (hq : 8 ≤ q) : cv q * (2 * q) ≤ 48 * Real.exp (1 / 4) / q := by
  have hq' : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < ((q : ℝ) - 2) * ((q : ℝ) - 3) := by nlinarith
  have he := Real.exp_pos (1 / 4 : ℝ)
  unfold cv
  rw [show Real.exp (1 / 4) * (8 / (((q : ℝ) - 2) * ((q : ℝ) - 3))) * (2 * q) =
    16 * Real.exp (1 / 4) * q / (((q : ℝ) - 2) * ((q : ℝ) - 3)) by field_simp; ring]
  rw [div_le_div_iff₀ hpos (by linarith)]
  have h2 : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 - 15 * q + 18 := by nlinarith
  nlinarith [mul_nonneg he.le h2]


/-! ### Singleton blocks and constants -/

private lemma psi_inr (af : ℝ) (s : W) (z : Finset W × Finset W) :
    psi E A y af (Sum.inr s) z = sglW A E.a E.b s z y / (C5 E af * 2 ^ ksz z) := by
  unfold psi
  congr 1
  simp only [rawF]
  rw [sum_ite_eq', if_pos]
  unfold flagSet
  simp

private lemma sglW_le (hA0 : 0 < A) (a b : ℕ) (s : W) (z : Finset W × Finset W) :
    sglW A a b s z y ≤ 2 := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast hA0
  unfold sglW
  split_ifs <;> first | (rw [div_le_iff₀ (by linarith)]; linarith) | norm_num

private lemma C5_ge {af : ℝ} (haf : 0 < af) : 8 ≤ C5 E af := by
  unfold C5
  have h1 : 1 ≤ Real.exp (8 * E.lam / af) := Real.one_le_exp (by have := lam_nn E; positivity)
  have h2 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  have h3 : 0 < Real.exp (2 * releaseC.{u}) := Real.exp_pos _
  calc (8 : ℝ) ≤ 2 * (1 + 0) * (1 + 16 * 1) * 1 := by norm_num
    _ ≤ _ := by gcongr

private lemma sat_exp {af : ℝ} (haf : 0 < af) (hA : af * q ≤ 2 * A) (hA0 : 0 < A)
    (i : Fin E.F.N) : 2 / (A : ℝ) * (E.sat i).card ≤ 8 * E.lam / af := by
  have hsc := E.sat_card i
  have hl := lam_nn E
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA0
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hA' haf]
  have t1 := mul_le_mul_of_nonneg_left hsc (by positivity : (0 : ℝ) ≤ 2 * af)
  have t2 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 4 * E.lam)
  nlinarith

private lemma C7_nn {af : ℝ} (haf : 0 < af) : 0 ≤ C7 E af := by
  unfold C7
  have := rC_nonneg.{u}
  have : 0 < Real.exp (2 * releaseC.{u} + 1) := Real.exp_pos _
  rw [zero_mul, add_zero]
  positivity

/-- The final numerical step of `route:hidden`. -/
private lemma final_arith {K C e4 Λ x n σ0 P q af cvq E1 HY Ssum Isum HS C5 C7 : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (he4 : 1 ≤ e4) (hΛ : 0 < Λ) (hn : 0 ≤ n) (hσ : 0 ≤ σ0)
    (hq : 0 < q) (haf : 0 < af) (hx : x ≤ 4 / (af * q)) (hcv : cvq ≤ 48 * e4 / q)
    (hE1 : 1 ≤ E1) (hP : P = (1 + K) * (1 + 16 * e4))
    (hHY : HY ≤ K * C * σ0 * (1 + 8 * e4) + cvq * ((1 + K) * (1 + C)) * n) (hHY0 : 0 ≤ HY)
    (hS : Ssum ≤ Λ) (hS0 : 0 ≤ Ssum) (hI : Isum ≤ P) (hHS : HS ≤ n * (x * Λ)) (hHS0 : 0 ≤ HS)
    (hC5 : C5 = 2 * P * Λ) (hC7 : C7 = 8 / af + 256 * (1 + C) * E1) :
    (HY * Ssum + Isum * HS) / C5 ≤ C7 * (n / q + σ0) := by
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hP0 : 0 ≤ P := by linarith
  have hC5p : 0 < C5 := by rw [hC5]; positivity
  have hnq : 0 ≤ n / q := div_nonneg hn hq.le
  have ha_ : K * C * σ0 * (1 + 8 * e4) ≤ 512 * E1 * P * (1 + C) * σ0 := by
    have h1 : K * C ≤ (1 + K) * (1 + C) := by nlinarith
    have h2 : K * C * (1 + 8 * e4) ≤ (1 + K) * (1 + C) * (1 + 16 * e4) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h3 : (1 + K) * (1 + C) * (1 + 16 * e4) ≤
        512 * E1 * ((1 + K) * (1 + C) * (1 + 16 * e4)) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    calc K * C * σ0 * (1 + 8 * e4) = (K * C * (1 + 8 * e4)) * σ0 := by ring
      _ ≤ (512 * E1 * ((1 + K) * (1 + C) * (1 + 16 * e4))) * σ0 :=
          mul_le_mul_of_nonneg_right (h2.trans h3) hσ
      _ = 512 * E1 * P * (1 + C) * σ0 := by rw [hP]; ring
  have hb_ : cvq * ((1 + K) * (1 + C)) * n ≤ 512 * E1 * P * (1 + C) * (n / q) := by
    have h1 : cvq * n ≤ 48 * e4 * (n / q) := by
      calc cvq * n ≤ 48 * e4 / q * n := mul_le_mul_of_nonneg_right hcv hn
        _ = 48 * e4 * (n / q) := by ring
    have h2 : 48 * e4 ≤ 512 * E1 * (1 + 16 * e4) := by nlinarith
    calc cvq * ((1 + K) * (1 + C)) * n = (cvq * n) * ((1 + K) * (1 + C)) := by ring
      _ ≤ (48 * e4 * (n / q)) * ((1 + K) * (1 + C)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (512 * E1 * (1 + 16 * e4) * (n / q)) * ((1 + K) * (1 + C)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hnq) (by positivity)
      _ = 512 * E1 * P * (1 + C) * (n / q) := by rw [hP]; ring
  have hc_ : P * n * x ≤ 2 * P * (8 / af) * (n / q) := by
    have h1 : n * x ≤ 4 / af * (n / q) := by
      calc n * x ≤ n * (4 / (af * q)) := mul_le_mul_of_nonneg_left hx hn
        _ = 4 / af * (n / q) := by field_simp
    have h2 : 4 / af * (n / q) ≤ 16 / af * (n / q) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) haf.le) hnq
    calc P * n * x = P * (n * x) := by ring
      _ ≤ P * (16 / af * (n / q)) := mul_le_mul_of_nonneg_left (h1.trans h2) hP0
      _ = 2 * P * (8 / af) * (n / q) := by ring
  have hd_ : 0 ≤ 2 * P * (8 / af) * σ0 := by positivity
  have hBY0 : 0 ≤ K * C * σ0 * (1 + 8 * e4) + cvq * ((1 + K) * (1 + C)) * n := hHY0.trans hHY
  have key : K * C * σ0 * (1 + 8 * e4) + cvq * ((1 + K) * (1 + C)) * n + P * n * x ≤
      2 * P * C7 * (n / q + σ0) := by
    rw [hC7]
    have : 2 * P * (8 / af + 256 * (1 + C) * E1) * (n / q + σ0) =
        2 * P * (8 / af) * (n / q) + 2 * P * (8 / af) * σ0 +
          512 * E1 * P * (1 + C) * (n / q) + 512 * E1 * P * (1 + C) * σ0 := by ring
    rw [this]
    linarith
  rw [div_le_iff₀ hC5p]
  calc HY * Ssum + Isum * HS
      ≤ (K * C * σ0 * (1 + 8 * e4) + cvq * ((1 + K) * (1 + C)) * n) * Λ + P * (n * (x * Λ)) :=
        add_le_add (mul_le_mul hHY hS hS0 hBY0) (mul_le_mul hI hHS hHS0 hP0)
    _ = (K * C * σ0 * (1 + 8 * e4) + cvq * ((1 + K) * (1 + C)) * n + P * n * x) * Λ := by ring
    _ ≤ (2 * P * C7 * (n / q + σ0)) * Λ := mul_le_mul_of_nonneg_right key hΛ.le
    _ = C7 * (n / q + σ0) * C5 := by rw [hC5]; ring

/-- `route:hidden`, first part: the normalised record weights of a block sum to at most one. -/
theorem psi_sum (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) {af : ℝ} (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks) :
    ∑ z ∈ supps E β, psi E A y af β z ≤ 1 := by
  have hq4 : 4 ≤ q := by omega
  have hab := E.ne
  have hC5 := C5_pos (E := E) af
  cases β with
  | inl i =>
    have hfac := factor_sum (E := E) (A := A) (y := y) hq4 i af (fun _ => 1) (fun _ => 1)
      (fun _ => 0) (fun _ => zero_le_one) (fun _ => le_refl 0) (fun z _ _ => by norm_num)
    simp only [one_mul, zero_mul, sum_const_zero, mul_zero, add_zero] at hfac
    have hI := island_total (G := G) hq4 ha hb hab (E.F.Y i) y
    have hS := (sat_total A E.a E.b (E.sat i) y).trans
      (Real.exp_le_exp.mpr (sat_exp haf hA hA0 i))
    have hSn : 0 ≤ ∑ w ∈ (E.sat i).powerset ×ˢ (E.sat i).powerset,
        hSat A E.a E.b (E.sat i) y w := sum_nonneg fun w _ => hSat_nn _ _ _ _ _ _
    have hP : 0 ≤ (1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4)) := by
      positivity
    have hΛ : 0 < Real.exp (8 * E.lam / af) := Real.exp_pos _
    have hC5e : C5 E af = 2 * ((1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4))) *
        Real.exp (8 * E.lam / af) := by unfold C5; ring
    refine hfac.trans ?_
    rw [div_le_one hC5]
    calc _ ≤ (1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4)) *
          Real.exp (8 * E.lam / af) := mul_le_mul hI hS hSn hP
      _ ≤ C5 E af := by rw [hC5e]; nlinarith [mul_nonneg hP hΛ.le]
  | inr s =>
    have hC8 := C5_ge (E := E) haf
    have hcard : (supps E (Sum.inr s)).card = 4 := by
      simp [supps, Explorer.bset]
    calc ∑ z ∈ supps E (Sum.inr s), psi E A y af (Sum.inr s) z
        ≤ ∑ _z ∈ supps E (Sum.inr s), 2 / C5 E af := by
          refine sum_le_sum fun z _ => ?_
          rw [psi_inr]
          have h1 := sglW_nn A E.a E.b s z y
          calc sglW A E.a E.b s z y / (C5 E af * 2 ^ ksz z) ≤ sglW A E.a E.b s z y / C5 E af :=
                div_le_div_of_nonneg_left h1 hC5
                  (le_mul_of_one_le_right hC5.le (one_le_pow₀ (by norm_num)))
            _ ≤ 2 / C5 E af := div_le_div_of_nonneg_right (sglW_le hA0 _ _ _ _) hC5.le
      _ = 4 * (2 / C5 E af) := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hC5]
          linarith

/-- `route:hidden`: records with an original user at positions `V'` of `β` without
visible users cost at most `C₇ (|V'|/q + A_β(V'; y))`. -/
theorem psi_hidden (hq : 8 ≤ q) (ha : E.a < q) (hb : E.b < q) {af : ℝ} (haf : 0 < af)
    (hA : af * q ≤ 2 * A) (hA0 : 0 < A) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks)
    {V' : Finset W} (hV : V' ⊆ E.bset β) (hvis : Disjoint V' (vis E.a E.b y)) :
    ∑ z ∈ (supps E β).filter (fun z => (rows z ∩ V').Nonempty), psi E A y af β z ≤
      C7 E af * ((V'.card : ℝ) / q + E.A β V' y) := by
  have hq4 : 4 ≤ q := by omega
  have hab := E.ne
  have hC := rC_nonneg.{u}
  have hC5 := C5_pos (E := E) af
  have hC7 := C7_nn (E := E) haf
  have hq8 : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA0
  have hAβ := E.A_nonneg β V' y
  rw [sum_filter]
  cases β with
  | inl i =>
    have hsplit : ∀ z : Finset W × Finset W, z.1 ⊆ E.sb i → z.2 ⊆ E.sb i →
        (if (rows z ∩ V').Nonempty then (1 : ℝ) else 0) ≤
          (if (rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) ∩ V').Nonempty then 1 else 0) +
          (if (rows (z.1 ∩ E.sat i, z.2 ∩ E.sat i) ∩ V').Nonempty then 1 else 0) := by
      intro z hz1 hz2
      have h1 : (0 : ℝ) ≤
          if (rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) ∩ V').Nonempty then 1 else 0 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤
          if (rows (z.1 ∩ E.sat i, z.2 ∩ E.sat i) ∩ V').Nonempty then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases h : (rows z ∩ V').Nonempty
      · rw [if_pos h]
        obtain ⟨v, hv⟩ := h
        obtain ⟨hvr, hvV⟩ := mem_inter.mp hv
        have hvsb : v ∈ E.F.Y i ∪ E.sat i := (union_subset hz1 hz2) hvr
        have rY : rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) = rows z ∩ E.F.Y i :=
          (union_inter_distrib_right _ _ _).symm
        have rS : rows (z.1 ∩ E.sat i, z.2 ∩ E.sat i) = rows z ∩ E.sat i :=
          (union_inter_distrib_right _ _ _).symm
        rcases mem_union.mp hvsb with hY | hS
        · rw [if_pos (show (rows (z.1 ∩ E.F.Y i, z.2 ∩ E.F.Y i) ∩ V').Nonempty from
            ⟨v, by rw [rY]; exact mem_inter.mpr ⟨mem_inter.mpr ⟨hvr, hY⟩, hvV⟩⟩)]
          linarith
        · rw [if_pos (show (rows (z.1 ∩ E.sat i, z.2 ∩ E.sat i) ∩ V').Nonempty from
            ⟨v, by rw [rS]; exact mem_inter.mpr ⟨mem_inter.mpr ⟨hvr, hS⟩, hvV⟩⟩)]
          linarith
      · rw [if_neg h]; linarith
    have hfac := factor_sum (E := E) (A := A) (y := y) hq4 i af
      (fun z => if (rows z ∩ V').Nonempty then 1 else 0)
      (fun u => if (rows u ∩ V').Nonempty then 1 else 0)
      (fun w => if (rows w ∩ V').Nonempty then 1 else 0)
      (fun u => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num) hsplit
    beta_reduce at hfac
    have hL : ∑ z ∈ supps E (Sum.inl i),
        (if (rows z ∩ V').Nonempty then psi E A y af (Sum.inl i) z else 0) =
        ∑ z ∈ supps E (Sum.inl i),
          (if (rows z ∩ V').Nonempty then (1 : ℝ) else 0) * psi E A y af (Sum.inl i) z :=
      sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [hL]
    refine hfac.trans ?_
    have hσA : E.A (Sum.inl i) V' y = ∑ m ∈ vis E.a E.b y ∩ E.F.Y i,
        Endpoint.Explore.shadow (nonnb G (E.F.Y i)) V' m := by
      show ∑ u ∈ (E.F.Y i).filter (E.IsUser y), Endpoint.Explore.shadow (nonnb G (E.F.Y i)) V' u
        = _
      congr 1
      ext v
      simp only [mem_filter, mem_inter, vis, mem_univ, true_and, Explorer.IsUser]
      tauto
    rw [hσA]
    have hxS := sat_exp (E := E) haf hA hA0 i
    have hx0 : (0 : ℝ) ≤ 2 / (A : ℝ) := by positivity
    refine final_arith (K := Real.exp (2 * releaseC.{u})) (C := releaseC.{u})
      (e4 := Real.exp (1 / 4)) (Λ := Real.exp (8 * E.lam / af)) (x := 2 / (A : ℝ))
      (cvq := cv q * (2 * q)) (E1 := Real.exp (2 * releaseC.{u} + 1))
      (P := (1 + Real.exp (2 * releaseC.{u})) * (1 + 16 * Real.exp (1 / 4)))
      (Real.exp_pos _).le hC (Real.one_le_exp (by norm_num)) (Real.exp_pos _)
      (Nat.cast_nonneg _) (sum_nonneg fun m _ => Endpoint.Explore.shadow_nonneg _ _ _)
      hqpos haf ?_ (cv_q hq) (Real.one_le_exp (by positivity)) rfl
      (island_hits (G := G) hq4 ha hb hab (E.F.Y i) y V' hvis)
      (sum_nonneg fun u _ => mul_nonneg (by split_ifs <;> norm_num) (gY_nn hq4 _ _ _ _ _))
      ((sat_total A E.a E.b (E.sat i) y).trans (Real.exp_le_exp.mpr hxS))
      (sum_nonneg fun w _ => hSat_nn _ _ _ _ _ _)
      (island_total (G := G) hq4 ha hb hab (E.F.Y i) y)
      ((sat_hits A E.a E.b (E.sat i) y V' hvis).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxS) hx0) (Nat.cast_nonneg _)))
      (sum_nonneg fun w _ => mul_nonneg (by split_ifs <;> norm_num) (hSat_nn _ _ _ _ _ _))
      (by unfold C5; ring) (by unfold C7; ring)
    rw [div_le_div_iff₀ hA' (mul_pos haf hqpos)]
    linarith
  | inr s =>
    have hV1 : V' ⊆ {s} := hV
    by_cases hs : s ∈ V'
    · have hVs : V' = {s} := Subset.antisymm hV1 (singleton_subset_iff.mpr hs)
      have hsv : s ∉ vis E.a E.b y := disjoint_left.mp hvis hs
      have hC8 := C5_ge (E := E) haf
      have hcard : (supps E (Sum.inr s)).card = 4 := by
        simp [supps, Explorer.bset]
      have hterm : ∀ z ∈ supps E (Sum.inr s),
          (if (rows z ∩ V').Nonempty then psi E A y af (Sum.inr s) z else 0) ≤
            1 / (A * C5 E af) := by
        intro z _
        have hpos : (0 : ℝ) ≤ 1 / (A * C5 E af) := by positivity
        split_ifs with h
        · rw [psi_inr]
          unfold sglW
          have hz0 : z ≠ (∅, ∅) := by
            rintro rfl
            simp [rows] at h
          rw [if_neg hz0]
          by_cases h2 : z = ({s}, ∅) ∨ z = (∅, {s})
          · rw [if_pos h2, if_neg hsv]
            have hk : ksz z = 1 := by rcases h2 with rfl | rfl <;> simp [ksz]
            rw [hk]
            apply le_of_eq
            field_simp
          · rw [if_neg h2, zero_div]; exact hpos
        · exact hpos
      calc _ ≤ ∑ _z ∈ supps E (Sum.inr s), 1 / (A * C5 E af) := sum_le_sum hterm
        _ = 4 * (1 / (A * C5 E af)) := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
        _ ≤ C7 E af * ((V'.card : ℝ) / q + E.A (Sum.inr s) V' y) := by
          rw [hVs, card_singleton, Nat.cast_one]
          have h1 : 4 * (1 / (A * C5 E af)) ≤ 8 / (af * q) := by
            rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h2 : 8 / (af * q) ≤ C7 E af * (1 / q) := by
            unfold C7
            rw [zero_mul, add_zero]
            have : 0 ≤ 256 * (1 + releaseC.{u}) * Real.exp (2 * releaseC.{u} + 1) := by
              positivity
            rw [show 8 / (af * q) = 8 / af * (1 / q) by field_simp]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h3 : C7 E af * (1 / q) ≤ C7 E af * (1 / q + E.A (Sum.inr s) {s} y) :=
            mul_le_mul_of_nonneg_left (by linarith [E.A_nonneg (Sum.inr s) {s} y]) hC7
          linarith
    · have hV0 : V' = ∅ :=
        eq_empty_of_forall_notMem fun v hv => hs ((mem_singleton.mp (hV1 hv)) ▸ hv)
      subst hV0
      simp only [inter_empty, Finset.not_nonempty_empty, if_false, sum_const_zero]
      exact mul_nonneg hC7 (add_nonneg (by positivity) (E.A_nonneg _ _ _))

end Endpoint.External.RouteVisits
