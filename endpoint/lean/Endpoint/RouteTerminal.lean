import Endpoint.RoutePreimage
import Endpoint.Terminal

/-! # The terminal edge law and its conditional paths

Disintegrate the ordinary joint lift law over the terminal history and
label. A bound on incident residual edge weights controls both orientation
marginals. An exceptional set on the original coloring space is charged
only once, before any path congestion factor.
-/

namespace Endpoint

open ColoringFiveQuarters Finset Routing
open scoped Classical

noncomputable section

universe u

variable {W H : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
    {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}

namespace TerminalLaw

variable (t : TerminalLaw G q f p k₀)

abbrev Outcome := (H × Fin t.pins) × Fin t.labels

def outcome (u : Fin t.lifts) : t.Outcome := (t.history u, t.label u)

def outcomeMass (z : t.Outcome) : ℝ := load t.joint.joint t.outcome z

lemma outcome_nonneg (z : t.Outcome) : 0 ≤ t.outcomeMass z := by
  unfold outcomeMass load
  exact sum_nonneg fun i _ => by split <;> simp [t.joint.nonneg]

end TerminalLaw

namespace TerminalEdges

variable {t : TerminalLaw G q f p k₀} (E : TerminalEdges t)

def finish (e : Fin E.count) (b : Bool) : t.Outcome :=
  (E.history e, if b then E.right e else E.left e)

/-- Total residual edge mass incident at either end of the outcome. -/
def incidenceAt (z : t.Outcome) : ℝ :=
  load E.weight (fun e => E.finish e false) z +
  load E.weight (fun e => E.finish e true) z

def IncidenceBound (J : ℝ) : Prop := ∀ z, E.incidenceAt z ≤ J * t.outcomeMass z

lemma edge_le_incidence (e : Fin E.count) (b : Bool) :
    E.weight e ≤ E.incidenceAt (E.finish e b) := by
  let z := E.finish e b
  have hm (b' : Bool) : 0 ≤ load E.weight (fun i => E.finish i b') z :=
    sum_nonneg fun i _ => by split <;> simp [E.nonneg]
  have hl : E.weight e ≤ load E.weight (fun i => E.finish i b) z := by
    have h := single_le_sum
      (f := fun i => if E.finish i b = z then E.weight i else 0)
      (fun i (_ : i ∈ univ) => by split <;> simp [E.nonneg]) (mem_univ e)
    rw [if_pos (show E.finish e b = z from rfl)] at h
    exact h
  refine hl.trans ?_
  change _ ≤ E.incidenceAt z
  cases b
  · exact le_add_of_nonneg_right (hm true)
  · exact le_add_of_nonneg_left (hm false)

variable {J : ℝ} (h : E.IncidenceBound J) (good : Fin E.count → Fin t.lifts → Bool)

/-- The edge weight times the ordinary conditional probability of the
given original lift, without conditioning on the good event. -/
def liftMass (e : Fin E.count) (b : Bool) (u : Fin t.lifts) : ℝ :=
  if t.outcome u = E.finish e b then
    E.weight e / t.outcomeMass (E.finish e b) * t.joint.joint u
  else 0

include h in
lemma sum_liftMass (e : Fin E.count) (b : Bool) :
    ∑ u, E.liftMass e b u = E.weight e := by
  calc
    _ = E.weight e / t.outcomeMass (E.finish e b) * t.outcomeMass (E.finish e b) := by
      conv => rhs; rhs; unfold TerminalLaw.outcomeMass load
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      unfold liftMass
      split <;> simp
    _ = _ := by
      by_cases hz : t.outcomeMass (E.finish e b) = 0
      · have he := (E.edge_le_incidence e b).trans (h _)
        rw [hz, mul_zero] at he
        rw [le_antisymm he (E.nonneg e)]
        simp
      · exact div_mul_cancel₀ _ hz

def lifts (h : E.IncidenceBound J) (good : Fin E.count → Fin t.lifts → Bool) :
    EdgeLifts t.joint (Fin E.count) where
  weight := E.weight
  endpoint e b := t.value (E.finish e b).1 (E.finish e b).2
  mass := E.liftMass
  nonneg e b u := by
    unfold liftMass
    split
    · exact mul_nonneg (div_nonneg (E.nonneg e) (t.outcome_nonneg _)) (t.joint.nonneg u)
    · exact le_rfl
  total := E.sum_liftMass h
  supported e b u hmem := by
    unfold liftMass at hmem
    split at hmem
    · rename_i heq
      rw [← heq]
      exact t.projected u
    · contradiction
  good := good

lemma incidence_eq (u : Fin t.lifts) :
    (E.lifts h good).incidence u =
      E.incidenceAt (t.outcome u) * (t.joint.joint u / t.outcomeMass (t.outcome u)) := by
  unfold EdgeLifts.incidence incidenceAt load
  rw [sum_add_distrib, add_mul, sum_mul, sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro e _ <;>
    simp only [lifts, liftMass] <;> split
  all_goals
    rename_i he
    first
    | rw [if_neg (Ne.symm he), zero_mul]
    | rw [if_pos he.symm, ← he]
      ring

lemma incidence_le (u : Fin t.lifts) :
    (E.lifts h good).incidence u ≤ J * t.joint.joint u := by
  rw [E.incidence_eq h good]
  have hu := t.joint.nonneg u
  by_cases hz : t.outcomeMass (t.outcome u) = 0
  · have he := single_le_sum
      (f := fun i => if t.outcome i = t.outcome u then t.joint.joint i else 0)
      (fun i (_ : i ∈ univ) => by split <;> simp [t.joint.nonneg]) (mem_univ u)
    rw [if_pos rfl] at he
    change t.joint.joint u ≤ t.outcomeMass (t.outcome u) at he
    have : t.joint.joint u = 0 := le_antisymm (he.trans_eq hz) hu
    simp [this]
  · refine (mul_le_mul_of_nonneg_right (h _) (div_nonneg hu (t.outcome_nonneg _))).trans_eq ?_
    field_simp

lemma delta_sq (e : Fin E.count) (b : Bool) :
    E.delta e ^ 2 =
      ((E.lifts h good).endpoint e b - (E.lifts h good).endpoint e (!b)) ^ 2 := by
  cases b <;> simp [lifts, delta, finish]
  ring

/-- A single exceptional set on the original space suffices for all
marked lifts. The history sum is taken at each original coloring. -/
lemma exceptional_cost
    (bad : Finset ↥(Ω G (unifList q))) (hJ : 0 ≤ J)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card) :
    ∑ u, (E.lifts h good).discard.mass u * f (t.joint.base u) ^ 2 ≤
      J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2 := by
  let w : ↥(Ω G (unifList q)) → ℝ := fun x => if x ∈ bad then f x ^ 2 else 0
  let μ : ↥(Ω G (unifList q)) → ℝ := fun _ => 1 / (Ω G (unifList q)).card
  have hc := charge (μ := μ) (K := 1)
    (show ∀ x, load t.joint.joint t.joint.base x ≤ 1 * μ x from
      fun x => (hμ x).trans_eq (one_mul (μ x)).symm)
    w (fun x => by unfold w; split <;> positivity)
  rw [one_mul] at hc
  calc
    _ ≤ J * ∑ u, t.joint.joint u * w (t.joint.base u) := by
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      by_cases hb : t.joint.base u ∈ bad
      · simp only [w, if_pos hb, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (((E.lifts h good).bad_le _).trans
            (((E.lifts h good).bad_incidence_le _).trans (E.incidence_le h good u)))
          (sq_nonneg _)
      · have hz : (E.lifts h good).badIncidence u = 0 := by
          refine sum_eq_zero fun e _ => ?_
          cases hg : good e u with
          | true => simp [lifts, hg]
          | false =>
            have hs (b : Bool) : t.outcome u ≠ E.finish e b :=
              fun he => hb (hbad e b u he hg)
            simp [lifts, liftMass, hg, hs]
        simp only [w, if_neg hb, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (((E.lifts h good).bad_le u).trans_eq hz) (sq_nonneg _)
    _ ≤ J * ∑ x, μ x * w x := mul_le_mul_of_nonneg_left hc hJ
    _ = _ := by
      have he : univ.filter (fun x => x ∈ bad) = bad := by ext; simp
      simp only [w, μ, mul_ite, mul_zero, ← sum_filter, he]

/-- A positive chosen source evaluates to the selected endpoint. It
remains to check only the outcome of the opposite lift. -/
lemma oriented_ends (e : Fin E.count) (u v : Fin t.lifts)
    (hs : (E.lifts h good).source e u ≠ 0)
    (hd : t.outcome v = E.finish e (!(E.lifts h good).side e)) :
    E.delta e ^ 2 = (t.joint.F u - t.joint.F v) ^ 2 := by
  rw [E.delta_sq h good e ((E.lifts h good).side e),
    ((E.lifts h good).source_support e u hs).2]
  have hv : t.joint.F v = (E.lifts h good).endpoint e (!(E.lifts h good).side e) :=
    (t.projected v).trans (congrArg (fun z : t.Outcome => t.value z.1 z.2) hd)
  rw [hv]

include h in
lemma liftMass_le (e : Fin E.count) (b : Bool) (u : Fin t.lifts) :
    E.liftMass e b u ≤ J * t.joint.joint u := by
  let A := E.lifts h (fun _ _ => true)
  have hle : (A.mass e false u + A.mass e true u) ≤ A.incidence u :=
    single_le_sum (f := fun i => A.mass i false u + A.mass i true u)
      (fun i _ => add_nonneg (A.nonneg _ _ _) (A.nonneg _ _ _)) (mem_univ e)
  refine le_trans ?_ (hle.trans (E.incidence_le h _ u))
  cases b
  · exact le_add_of_nonneg_right (A.nonneg _ _ _)
  · exact le_add_of_nonneg_left (A.nonneg _ _ _)

section Assembly

variable {blocks pathCount length d A : ℕ}
    {mean : Fin blocks → ↥(Ω G (unifList q)) → ℝ}
    (R : Paths ↥(Ω G (unifList q)) (Fin t.lifts) (Fin blocks) (Fin pathCount)
      length t.joint mean)
    (g : Fin pathCount → Fin E.count)

/-- Build terminal data from conditional path kernels. Edge coverage,
source and destination congestion, discarded mass, and the cost of the
merged exceptional set are derived here. The geometric inputs are local
reconstruction and probability estimates, plus the visit and block bounds. -/
def ofConditionalPaths {T : Type*} [Fintype T] [DecidableEq T]
    (tag : Fin pathCount → T) (region : Fin t.lifts → T → Finset W)
    (moved : Fin pathCount → Finset W) (old : Fin pathCount → W → Bool)
    (bad : Finset ↥(Ω G (unifList q)))
    {M B K F a : ℝ} {l : ℕ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (ha : 0 < a) (hq : 0 < q)
    (hn : (E.lifts h good).Normalized R g)
    (hs : ∀ i, (E.lifts h good).source (g i) (R.src i) ≠ 0)
    (hd : ∀ i, t.outcome (R.dst i) = E.finish (g i) (!(E.lifts h good).side (g i)))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hsize : ∀ u z, (region u z).card ≤ q * l)
    (hsub : ∀ i, moved i ⊆ region (R.dst i) (tag i))
    (hdecode : ∀ i i', R.dst i' = R.dst i → tag i' = tag i → moved i' = moved i →
      (∀ v ∈ moved i, old i' v = old i v) → g i' = g i ∧ R.src i' = R.src i)
    (hlike : ∀ i, t.joint.joint (R.src i) ≤ K * t.joint.joint (R.dst i))
    (hdraw : ∀ i,
      ∑ i' ∈ univ.filter (fun i' =>
        R.dst i' = R.dst i ∧ g i' = g i ∧ R.src i' = R.src i), R.weight i' ≤
          (2 / (a * q)) ^ (moved i).card)
    (hv : ∀ x, ((E.lifts h good).routed R g).visits x ≤ M * (1 / (Ω G (unifList q)).card))
    (hblock : ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        departure (fun y : ↥(Ω G (unifList q)) => f y) mean x ≤
      B * finInner (Ω G (unifList q)) f (Lop G (unifList q) f))
    (hfirst : 2 * J ≤ F)
    (hlast : Fintype.card T * (2 * (J * K)) * Real.exp (4 * l / a) ≤ F)
    (henergy : 12 * (length : ℝ) * M * B ≤ ((Fintype.card W : ℝ) + 1) ^ A)
    (hloss : 6 * F + 8 * J ≤ ((Fintype.card W : ℝ) + 1) ^ A)
    (herror : 8 * (J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ d) :
    TerminalData G q f p k₀ d A where
  law := t
  edges := E
  blocks := blocks
  pathCount := pathCount
  discarded := E.count
  length := length
  mean := mean
  routes := (E.lifts h good).routed R g
  failed := (E.lifts h good).discard
  goodEdge := g
  badEdge := id
  cover e := ((E.lifts h good).cover_eq R g hn e).ge
  goodEnds i := E.oriented_ends h good _ _ _ (hs i) (hd i)
  badEnds e := E.delta_sq h good e false
  visitFactor := M
  endpointFactor := F
  badFactor := J
  blockFactor := B
  exceptional := J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2
  visit_nonneg := hM
  visits := hv
  sources u := ((E.lifts h good).sources R g hn (E.incidence_le h good) u).trans
    (mul_le_mul_of_nonneg_right hfirst (t.joint.nonneg _))
  destinations u := by
    have hdu (i : Fin pathCount) (hi : i ∈ (E.lifts h good).arriving R g u) :
        R.dst i = u := (mem_filter.mp hi).2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlast (t.joint.nonneg u))
    refine (E.lifts h good).destinations R g u tag (region u) moved old
      (mul_nonneg hJ hK) ha hq (hsize u) ?_ ?_ ?_ ?_
    · exact fun i hi => hdu i hi ▸ hsub i
    · exact fun i hi i' hi' => hdecode i i' ((hdu i' hi').trans (hdu i hi).symm)
    · intro i hi
      rw [mul_assoc, ← hdu i hi]
      exact (E.liftMass_le h _ _ _).trans (mul_le_mul_of_nonneg_left (hlike i) hJ)
    · intro i hi
      rw [← hdu i hi]
      exact hdraw i
  bad_load u := ((E.lifts h good).bad_le u).trans
    (((E.lifts h good).bad_incidence_le u).trans (E.incidence_le h good u))
  bad_cost := E.exceptional_cost h good bad hJ hbad hμ
  block := hblock
  energy_budget := henergy
  loss_budget := hloss
  error_budget := herror

end Assembly

end TerminalEdges

end

end Endpoint
