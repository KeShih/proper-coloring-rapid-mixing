import Endpoint.ActualLikelihood
import Endpoint.FrameNat

/-! # Forbidden boundary colors from the actual report history -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [NeZero q] in
private theorem forbid_support {s : Finset V} {y : Index V (Fin q)} {v : V} {c : Fin q}
    (hy : weight s y ≠ 0) (ht : tests y v = .forbid c) : v ∈ s := by
  rcases y with _ | j | ⟨a,b,P,N⟩
  · cases ht
  · simp only [tests] at ht
    split at ht <;> contradiction
  · simp only [tests,named] at ht
    split_ifs at ht with hP hN
    rw [weight] at hy
    split at hy
    · rename_i hh
      exact hh.2.2.1 hN
    · contradiction

/-- Every erased neighbor can exclude at most one color from the draw at a site
that was still real when the report was made. -/
def ReportLog.prohibitions (r : ReportLog V (Fin q)) (v : V) : Finset ℕ :=
  ((G.neighborFinset v ∩ r.erased).filter fun i =>
      v ∉ r.past i ∧ (tests (r.report i) v).virtualSlot.isSome).image
    fun i => ((tests (r.report i) v).virtualSlot.getD 0).val

namespace Frame

variable (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

local notation "A" => (initial G h)
local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "E" => (Fintype.equivFin (JointExperiment.Support J))

variable (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
local notation "x" => (sourceColor G h f d j D H b n k₀ u)
local notation "r" => (sourceRecord G h f d j D H b n k₀ u)
local notation "F" => (sourceLog G h f d j D H b n k₀ u)

abbrev actualForbid := (F).prohibitions G

theorem actual_forbid_card (v : V) : (((F).prohibitions G v).card : ℝ) ≤ D := by
  refine le_trans ?_ ((lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).2 v)
  apply Nat.cast_le.mpr
  exact card_image_le.trans ((card_filter_le _ _).trans (card_le_card
    (inter_subset_inter Subset.rfl ((A).erased_subset d j r))))

theorem actual_weight (i : V) (hi : i ∈ (F).erased) :
    weight (G.neighborFinset i) ((F).report i) ≠ 0 := by
  have hn : (L).joint.joint u ≠ 0 := ((E).symm u).property.ne'
  rw [actual_likelihood, Routing.likelihood] at hn
  have hz := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hn)) i hi
  unfold ReportLaw.mass at hz
  split at hz
  · intro hw
    exact hz (by rw [hw,zero_div])
  · exact (hz (zero_div _)).elim

theorem actual_negB {l : List V} {c : V → ℕ}
    (hc : ∀ v ∈ l, c v < q ∧ c v ∉ (F).prohibitions G v)
    (i : V) (hi : i ∈ (F).erased) (v : V) (hv : v ∈ l.toFinset)
    (hp : v ∉ (F).past i) :
    tests ((F).report i) v ≠ .forbid (finColor q c v) := by
  intro ht
  obtain ⟨hlt, hn⟩ := hc v (List.mem_toFinset.mp hv)
  have hadj := forbid_support (actual_weight G h f d j D H b n k₀ u i hi) ht
  rw [SimpleGraph.mem_neighborFinset] at hadj
  apply hn
  refine mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_inter.mpr ⟨by simpa using hadj.symm,hi⟩,hp,?_⟩,?_⟩
  · rw [ht]
    rfl
  · rw [ht]
    exact finOf_val hlt

theorem actual_floor {a₀ q₀ : ℝ}
    (hf : ∀ s : S, 2 * (a₀*q₀) ≤ ((avail G (unifList q) x (j s)).card : ℝ))
    (i : V) (hi : i ∈ (F).erased) :
    2 * (a₀*q₀) ≤ ((Reports.legal (G.neighborFinset i)
      (fun v => some (finColor q x v))).card : ℝ) := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp ((A).erased_subset d j r hi)
  have hv : Fin.val ∘ finColor q x = x := by
    funext v
    exact finOf_val (mem_range.mp (((mem_Ω_iff ..).mp ((L).joint.base u).property).1 v))
  have he := initial_availCard G h (finColor q x) (j s)
  rw [hv] at he
  refine (hf s).trans_eq (congrArg (Nat.cast : ℕ → ℝ) (he.symm.trans ?_))
  change (avail G (fun _ => univ) (finColor q x) (j s)).card = _
  congr 1
  ext e
  simp [avail, Reports.legal, Reports.holders, card_eq_zero, eq_empty_iff_forall_notMem]

end Frame
end Endpoint.History
end
