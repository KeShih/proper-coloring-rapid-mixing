import Endpoint.OrderCountChannel
import Endpoint.HistoryLaw

/-! # The actual ordered report experiment as an observation channel -/

namespace Endpoint.History.Frame

open ColoringFiveQuarters Finset Endpoint.Order

noncomputable section

variable {S V C : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V)

/-- A mark selects feasible traces whose terminal list problem and
report weight product are unchanged under every insertion. -/
def reorderable (h : Record S V C (t+1)) : Prop :=
  0 < A.mass d (schedule j h) h.2 ∧
    ∀ r, A.childSpace d j (reorder r h) = A.childSpace d j h ∧
      A.product d (schedule j (reorder r h)) (reorder r h).2 =
        A.product d (schedule j h) h.2

def orderedBranches (mark : Record S V C (t+1) → Prop)
    (hm : ∀ h, mark h → A.reorderable d j h) :
    Branches S (Event V C) (V → C) t where
  marked := mark
  mass h := A.mass d (schedule j h) h.2
  law := A.childLaw d j
  nonneg h := A.mass_nonneg _ _ _
  possible h hh := (hm h hh).1
  agree h hh r x := by
    obtain ⟨hs,hp⟩ := (hm h hh).2 r
    simp only [childLaw, hs, history_mass, hp]
    unfold childSpace at hs
    rw [hs]

def emission (u : Fin t ↪ S) (y : V → C) (z : Trace V C t × (V → C)) : ℝ :=
  A.path d (j ∘ u) z.1 y *
    (if Frame.project d (j ∘ u) z.1 y = z.2 then 1 else 0)

omit [Fintype S] [DecidableEq S] in
lemma emission_total (u : Fin t ↪ S) (y : V → C) (hy : y ∈ A.space) :
    ∑ z, A.emission d j u y z = 1 := by
  rw [Fintype.sum_prod_type, ← A.path_sum d (j ∘ u) hy]
  simp [emission]

omit [Fintype S] [DecidableEq S] in
lemma emission_law (u : Fin t ↪ S) (r : Trace V C t) (x : V → C) :
    finE A.space (fun y => A.emission d j u y (r,x)) =
      A.mass d (j ∘ u) r * (A.childLaw d j (u,r)).prob x := by
  let f := fun y : V → C => if y = x then (1 : ℝ) else 0
  have hp : A.mass d (j ∘ u) r * finE (A.finish d (j ∘ u) r).space f =
      A.mass d (j ∘ u) r * (A.childLaw d j (u,r)).mean f := by
    unfold childLaw childSpace
    change _ = _ * (padded (fun _ => d) (A.finish d (j ∘ u) r).space).mean f
    by_cases hn : (A.finish d (j ∘ u) r).space.Nonempty
    · rw [padded_mean _ _ hn]
    · simp [history_mass,not_nonempty_iff_eq_empty.mp hn]
  refine (A.posterior d (j ∘ u) r f).trans (hp.trans ?_)
  simp [Insertion.Law.mean, f]

def observation (mark : Record S V C (t+1) → Prop)
    (hm : ∀ h, mark h → A.reorderable d j h) :
    Channel A.graph A.palette j (A.orderedBranches d j mark hm) where
  k u := A.emission d j u
  nonneg u y _ z := mul_nonneg (A.path_nonneg _ _ _ _) (by split <;> norm_num)
  total := A.emission_total d j
  joint := A.emission_law d j
  read _ x := x
  read_same _ _ _ _ _ := rfl
  read_ext u y _ z hz v hv := by
    have he : Frame.project d (j ∘ u) z.1 y = z.2 := by
      by_contra h
      simp [emission,h] at hz
    rw [← he]
    exact Frame.exterior d (j ∘ u) z.1 y v (fun i hi =>
      hv (mem_image.mpr ⟨u i, mem_image.mpr ⟨i,mem_univ _,rfl⟩,hi⟩))

end

end Endpoint.History.Frame
