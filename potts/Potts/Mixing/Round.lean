import Potts.Mixing.Family
import Potts.Prob.EfronStein

/-! # One round of the finite localization (DISCRETE.md, linear heating)

Given a law `π = pw G β A`, a set `E` of edges and inspection probabilities
`p e ∈ [0, 1]`, one round inspects every edge of `E` independently
(`bern p E S`). An inspected edge with unlike end labels is *reported*
together with the labels of its ends. A report is a pair `(R, τ)`: the
reported edges `R ⊆ E` and the labels `τ` on their ends (a point of the
cube that vanishes off the ends of `R`).

`reportW G p E π r x` is the joint weight of the report `r` and the hidden
state `x`. Summed over all reports it gives back `π` (`sum_reportW`). If
`β e = (1 - p e) γ e` on `E`, it is a nonnegative multiple of the posterior
`pw G (boost E γ β) (pinList A R τ)`: silence on an eligible unlike edge has
probability `1 - p e`, so the monochromatic factor of every edge of `E`
moves from `β e` to `γ e`, and the reported ends are pinned (`reportW_eq`).
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sites touched by a set of edges. -/
def endsSet (S : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ S, v ∈ e

/-- The labels of `x` on `U`, and `0` elsewhere. -/
def restr (U : Finset V) (x : V → ℕ) : V → ℕ := fun v => if v ∈ U then x v else 0

/-- Inspected edges whose ends carry different labels. -/
def reported (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℕ) (S : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  S.filter fun e => e ∉ mono G x

/-- The report produced by the inspected set `S` on the state `x`. -/
def report (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V)) (x : V → ℕ) :
    Finset (Sym2 V) × (V → ℕ) :=
  (reported G x S, restr (endsSet (reported G x S)) x)

/-- Pin the ends of `R` at the labels of `τ`. -/
def pinList (A : V → Finset ℕ) (R : Finset (Sym2 V)) (τ : V → ℕ) : V → Finset ℕ :=
  fun v => if v ∈ endsSet R then {τ v} else A v

/-- Replace the factor of every edge of `E` by `γ`. -/
def boost (E : Finset (Sym2 V)) (γ β : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ E then γ e else β e

/-- Joint weight of the report `r` and the hidden state `x`. -/
def reportW (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ) (E : Finset (Sym2 V))
    (π : (V → ℕ) → ℝ) (r : Finset (Sym2 V) × (V → ℕ)) (x : V → ℕ) : ℝ :=
  ∑ S ∈ E.powerset, bern p E S * π x * if report G S x = r then 1 else 0

/-- A report is *valid* for the lists `A` if `τ` vanishes off the ends of `R`,
labels these ends inside their lists, and every reported edge is unlike. -/
def ValidReport (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (r : Finset (Sym2 V) × (V → ℕ)) : Prop :=
  restr (endsSet r.1) r.2 = r.2 ∧ (∀ v ∈ endsSet r.1, r.2 v ∈ A v) ∧ ∀ e ∈ r.1, e ∉ mono G r.2

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (r : Finset (Sym2 V) × (V → ℕ)) : Decidable (ValidReport G A r) := by
  unfold ValidReport; infer_instance

/-- The constant in front of the posterior of a report. -/
def reportC (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ) (E : Finset (Sym2 V))
    (A : V → Finset ℕ) (r : Finset (Sym2 V) × (V → ℕ)) : ℝ :=
  if ValidReport G A r then bern p E r.1 else 0

/-- All reports: a set of edges of `E` and a point of the cube. -/
def reports (q : ℕ) (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V) × (V → ℕ)) :=
  E.powerset ×ˢ cube q

section Combinatorics

theorem mem_endsSet {S : Finset (Sym2 V)} {v : V} : v ∈ endsSet S ↔ ∃ e ∈ S, v ∈ e := by
  simp [endsSet]

theorem endsSet_singleton (e : Sym2 V) : endsSet {e} = ends e := by
  ext v; simp [endsSet, ends]

theorem endsSet_mono {R S : Finset (Sym2 V)} (h : R ⊆ S) : endsSet R ⊆ endsSet S := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_endsSet.1 hv
  exact mem_endsSet.2 ⟨e, h he, hve⟩

omit [DecidableEq V] in
theorem mem_mono_mk (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℕ} {u v : V} :
    s(u, v) ∈ mono G x ↔ G.Adj u v ∧ x u = x v := by
  simp [mono]

omit [DecidableEq V] in
/-- Monochromaticity of an edge depends only on the labels of its ends. -/
theorem mono_congr (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V → ℕ} {e : Sym2 V}
    (h : ∀ v ∈ e, x v = y v) : e ∈ mono G x ↔ e ∈ mono G y := by
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_mono_mk, mem_mono_mk, h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)]

theorem restr_mem_cube {q : ℕ} (hq : 0 < q) (U : Finset V) {x : V → ℕ} (hx : x ∈ cube q) :
    restr U x ∈ cube q := by
  simp only [cube, Fintype.mem_piFinset, restr] at hx ⊢
  intro v
  split_ifs
  · exact hx v
  · exact mem_range.2 hq

theorem report_mem {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hq : 0 < q)
    {E S : Finset (Sym2 V)} (hS : S ⊆ E) {x : V → ℕ} (hx : x ∈ cube q) :
    report G S x ∈ reports q E :=
  mem_product.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hS), restr_mem_cube hq _ hx⟩

/-- The report only depends on the labels on the ends of the inspected edges. -/
theorem report_congr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    {x y : V → ℕ} (h : ∀ v ∈ endsSet S, x v = y v) : report G S x = report G S y := by
  have hrep : reported G x S = reported G y S := by
    unfold reported
    refine filter_congr fun e he => ?_
    rw [mono_congr G fun v hv => h v (mem_endsSet.2 ⟨e, he, hv⟩)]
  unfold report
  rw [hrep]
  congr 1
  funext v
  unfold restr
  split_ifs with hv
  · exact h v (endsSet_mono (filter_subset _ _) hv)
  · rfl

omit [Fintype V] in
theorem restr_eq_iff {U : Finset V} {x τ : V → ℕ} :
    restr U x = τ ↔ restr U τ = τ ∧ ∀ v ∈ U, x v = τ v := by
  constructor
  · rintro rfl
    refine ⟨funext fun v => ?_, fun v hv => ?_⟩
    · simp only [restr]; split_ifs <;> rfl
    · simp [restr, hv]
  · rintro ⟨h1, h2⟩
    rw [← h1]
    funext v
    simp only [restr]
    split_ifs with hv
    · exact h2 v hv
    · rfl

theorem mem_piFinset_pinList {A : V → Finset ℕ} {R : Finset (Sym2 V)} {τ : V → ℕ}
    (hτ : ∀ v ∈ endsSet R, τ v ∈ A v) {x : V → ℕ} :
    x ∈ Fintype.piFinset (pinList A R τ) ↔
      x ∈ Fintype.piFinset A ∧ ∀ v ∈ endsSet R, x v = τ v := by
  simp only [Fintype.mem_piFinset, pinList]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · have := h v
      split_ifs at this with hv
      · rw [mem_singleton.1 this]; exact hτ v hv
      · exact this
    · have := h v
      rw [if_pos hv] at this
      exact mem_singleton.1 this
  · rintro ⟨h1, h2⟩ v
    split_ifs with hv
    · exact mem_singleton.2 (h2 v hv)
    · exact h1 v

theorem reported_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℕ}
    {E R S : Finset (Sym2 V)} (hR : R ⊆ E) :
    reported G x S = R ↔ (∀ e ∈ S, (e ∉ mono G x ↔ e ∈ R)) ∧ ∀ e ∈ E \ S, e ∉ R := by
  constructor
  · rintro rfl
    refine ⟨fun e he => ?_, fun e he hR' => ?_⟩
    · simp [reported, he]
    · exact (mem_sdiff.1 he).2 (mem_filter.1 hR').1
  · rintro ⟨h1, h2⟩
    ext e
    simp only [reported, mem_filter]
    constructor
    · rintro ⟨he, hm⟩; exact (h1 e he).1 hm
    · intro heR
      by_cases he : e ∈ S
      · exact ⟨he, (h1 e he).2 heR⟩
      · exact absurd heR (h2 e (mem_sdiff.2 ⟨hR heR, he⟩))

end Combinatorics

section Posterior

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Nonnegativity of the inspection law on subsets of `E`. -/
theorem bern_nonneg_of_subset {κ : Type*} [DecidableEq κ] {p : κ → ℝ} {E S : Finset κ}
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) (hS : S ⊆ E) : 0 ≤ bern p E S :=
  mul_nonneg (prod_nonneg fun k hk => (hp k (hS hk)).1)
    (prod_nonneg fun k hk => sub_nonneg.2 (hp k (mem_sdiff.1 hk).1).2)

theorem reportW_nonneg {p : Sym2 V → ℝ} {E : Finset (Sym2 V)} (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1)
    {π : (V → ℕ) → ℝ} (hπ : ∀ x, 0 ≤ π x) (r : Finset (Sym2 V) × (V → ℕ)) (x : V → ℕ) :
    0 ≤ reportW G p E π r x :=
  sum_nonneg fun S hS => mul_nonneg
    (mul_nonneg (bern_nonneg_of_subset hp (mem_powerset.1 hS)) (hπ x)) (by split <;> norm_num)

theorem reportC_nonneg {p : Sym2 V → ℝ} {E : Finset (Sym2 V)} (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1)
    (A : V → Finset ℕ) {r : Finset (Sym2 V) × (V → ℕ)} (hr : r.1 ⊆ E) :
    0 ≤ reportC G p E A r := by
  unfold reportC
  split
  · exact bern_nonneg_of_subset hp hr
  · exact le_rfl

/-- The reports partition the weight. -/
theorem sum_reportW {q : ℕ} (hq : 0 < q) (p : Sym2 V → ℝ) (E : Finset (Sym2 V))
    (π : (V → ℕ) → ℝ) {x : V → ℕ} (hx : x ∈ cube q) :
    ∑ r ∈ reports q E, reportW G p E π r x = π x := by
  unfold reportW
  rw [sum_comm]
  have h1 : ∀ S ∈ E.powerset, ∑ r ∈ reports q E,
      bern p E S * π x * (if report G S x = r then 1 else 0) = bern p E S * π x := by
    intro S hS
    rw [← mul_sum, sum_ite_eq, if_pos (report_mem hq (mem_powerset.1 hS) hx), mul_one]
  rw [sum_congr rfl h1, ← sum_mul, sum_bern, one_mul]

/-- The inspection law summed over the inspected sets with a given report set. -/
theorem sum_bern_reported (p : Sym2 V → ℝ) {E R : Finset (Sym2 V)} (hR : R ⊆ E) (x : V → ℕ) :
    ∑ S ∈ E.powerset, bern p E S * (if reported G x S = R then (1 : ℝ) else 0) =
      ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then 0 else p e)
        else (if e ∈ mono G x then 1 else 1 - p e)) := by
  have step : ∀ S ∈ E.powerset, bern p E S * (if reported G x S = R then (1 : ℝ) else 0) =
      (∏ e ∈ S, (p e * if (e ∉ mono G x ↔ e ∈ R) then 1 else 0)) *
        ∏ e ∈ E \ S, ((1 - p e) * if e ∉ R then 1 else 0) := by
    intro S _
    unfold bern
    rw [prod_mul_distrib, prod_mul_distrib, prod_boole, prod_boole]
    have key := reported_eq_iff G hR (x := x) (S := S)
    by_cases hA : ∀ e ∈ S, (e ∉ mono G x ↔ e ∈ R) <;> by_cases hB : ∀ e ∈ E \ S, e ∉ R
    · rw [if_pos (key.2 ⟨hA, hB⟩), if_pos hA, if_pos hB]; ring
    · rw [if_neg (fun h => hB (key.1 h).2), if_neg hB]; ring
    · rw [if_neg (fun h => hA (key.1 h).1), if_neg hA]; ring
    · rw [if_neg (fun h => hA (key.1 h).1), if_neg hA]; ring
  rw [sum_congr rfl step, ← prod_add]
  refine prod_congr rfl fun e _ => ?_
  by_cases h1 : e ∈ R <;> by_cases h2 : e ∈ mono G x <;> simp [h1, h2]

/-- Splitting off the labels of the report. -/
theorem reportW_split (p : Sym2 V → ℝ) (E : Finset (Sym2 V)) (π : (V → ℕ) → ℝ)
    (R : Finset (Sym2 V)) (τ x : V → ℕ) :
    reportW G p E π (R, τ) x = π x * (if restr (endsSet R) x = τ then 1 else 0) *
      ∑ S ∈ E.powerset, bern p E S * (if reported G x S = R then 1 else 0) := by
  unfold reportW
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  unfold report
  by_cases hS : reported G x S = R
  · simp only [hS, Prod.mk.injEq, true_and, if_true]; ring
  · simp [hS]

/-- The per-edge bookkeeping behind the posterior. -/
theorem prod_posterior {p β γ : Sym2 V → ℝ} {E R : Finset (Sym2 V)}
    (hγ : ∀ e ∈ E, β e = (1 - p e) * γ e) (hR : R ⊆ E) {x : V → ℕ}
    (hx : ∀ e ∈ R, e ∉ mono G x) :
    (∏ e ∈ mono G x, β e) * ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then 0 else p e)
        else (if e ∈ mono G x then 1 else 1 - p e)) =
      bern p E R * ∏ e ∈ mono G x, boost E γ β e := by
  have hfil : (mono G x).filter (· ∈ E) = E.filter (· ∈ mono G x) := by
    ext e; simp only [mem_filter]; tauto
  have hsplit : ∀ g : Sym2 V → ℝ, ∏ e ∈ mono G x, g e =
      (∏ e ∈ E, if e ∈ mono G x then g e else 1) *
        ∏ e ∈ (mono G x).filter (fun e => e ∉ E), g e := by
    intro g
    rw [← prod_filter_mul_prod_filter_not (mono G x) (· ∈ E), hfil, prod_filter]
  have hboost : ∏ e ∈ (mono G x).filter (fun e => e ∉ E), boost E γ β e =
      ∏ e ∈ (mono G x).filter (fun e => e ∉ E), β e :=
    prod_congr rfl fun e he => by simp [boost, (mem_filter.1 he).2]
  have hbern : bern p E R = ∏ e ∈ E, if e ∈ R then p e else 1 - p e := by
    unfold bern
    rw [prod_ite]
    congr 2
    · ext e; simp only [mem_filter]; exact ⟨fun h => ⟨hR h, h⟩, fun h => h.2⟩
    · ext e; simp [mem_sdiff]
  rw [hsplit β, hsplit (boost E γ β), hboost, hbern]
  have hedge : (∏ e ∈ E, if e ∈ mono G x then β e else 1) *
      ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then 0 else p e)
        else (if e ∈ mono G x then 1 else 1 - p e)) =
      (∏ e ∈ E, if e ∈ R then p e else 1 - p e) *
        ∏ e ∈ E, if e ∈ mono G x then boost E γ β e else 1 := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e he => ?_
    by_cases h1 : e ∈ R
    · simp [h1, hx e h1]
    · by_cases h2 : e ∈ mono G x
      · simp [h1, h2, boost, he, hγ e he]
      · simp [h1, h2]
  calc (∏ e ∈ E, if e ∈ mono G x then β e else 1) *
          (∏ e ∈ (mono G x).filter (fun e => e ∉ E), β e) *
        ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then 0 else p e)
          else (if e ∈ mono G x then 1 else 1 - p e))
      = ((∏ e ∈ E, if e ∈ mono G x then β e else 1) *
          ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then 0 else p e)
            else (if e ∈ mono G x then 1 else 1 - p e))) *
          ∏ e ∈ (mono G x).filter (fun e => e ∉ E), β e := by ring
    _ = _ := by rw [hedge]; ring

/-- Posterior of a report: a pinned Potts weight with the factors on `E`
moved from `β` to `γ`, where `β = (1 - p) γ` on `E`. -/
theorem reportW_eq {p β γ : Sym2 V → ℝ} {E : Finset (Sym2 V)}
    (hγ : ∀ e ∈ E, β e = (1 - p e) * γ e) (A : V → Finset ℕ)
    {r : Finset (Sym2 V) × (V → ℕ)} (hr : r.1 ⊆ E) (x : V → ℕ) :
    reportW G p E (pw G β A) r x =
      reportC G p E A r * pw G (boost E γ β) (pinList A r.1 r.2) x := by
  obtain ⟨R, τ⟩ := r
  simp only at hr ⊢
  rw [reportW_split, sum_bern_reported p hr x]
  by_cases hx : x ∈ Fintype.piFinset A ∧ restr (endsSet R) x = τ
  · obtain ⟨hxA, hxτ⟩ := hx
    obtain ⟨hcan, hagree⟩ := restr_eq_iff.1 hxτ
    have hτA : ∀ v ∈ endsSet R, τ v ∈ A v := fun v hv =>
      hagree v hv ▸ Fintype.mem_piFinset.1 hxA v
    have hmono : ∀ e ∈ R, (e ∈ mono G x ↔ e ∈ mono G τ) := fun e he =>
      mono_congr G fun v hv => hagree v (mem_endsSet.2 ⟨e, he, hv⟩)
    by_cases hval : ∀ e ∈ R, e ∉ mono G τ
    · have hV : ValidReport G A (R, τ) := ⟨hcan, hτA, hval⟩
      have hxA' : x ∈ Fintype.piFinset (pinList A R τ) :=
        (mem_piFinset_pinList hτA).2 ⟨hxA, hagree⟩
      unfold reportC pw
      rw [if_pos hV, if_pos hxA, if_pos hxτ, if_pos hxA']
      simp only [one_mul, mul_one]
      exact prod_posterior hγ hr fun e he hm => hval e he ((hmono e he).1 hm)
    · simp only [not_forall, not_not] at hval
      obtain ⟨e, he, hm⟩ := hval
      have hφ : ∏ e ∈ E, (if e ∈ R then (if e ∈ mono G x then (0 : ℝ) else p e)
          else (if e ∈ mono G x then 1 else 1 - p e)) = 0 :=
        prod_eq_zero (hr he) (by simp [he, (hmono e he).2 hm])
      have hC : reportC G p E A (R, τ) = 0 := by
        unfold reportC
        rw [if_neg]
        rintro ⟨_, _, h⟩
        exact h e he hm
      rw [hφ, hC]; ring
  · have hL : pw G β A x * (if restr (endsSet R) x = τ then 1 else 0) = 0 := by
      by_cases hxA : x ∈ Fintype.piFinset A
      · rw [if_neg (fun h => hx ⟨hxA, h⟩), mul_zero]
      · rw [pw_eq_zero_of_not_mem G β hxA, zero_mul]
    rw [hL, zero_mul]
    unfold reportC
    split_ifs with hV
    · obtain ⟨hcan, hτA, _⟩ := hV
      rw [pw_eq_zero_of_not_mem, mul_zero]
      intro hxA'
      obtain ⟨hxA, hagree⟩ := (mem_piFinset_pinList hτA).1 hxA'
      exact hx ⟨hxA, restr_eq_iff.2 ⟨hcan, hagree⟩⟩
    · rw [zero_mul]

end Posterior

end

end Potts.Loc
