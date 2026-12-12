import Endpoint.HistoryMean

/-! # Splitting off the final scheduled step -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History

variable {V C S : Type*} {t : ℕ}

abbrev Free (h : Record S V C t) := {i : S // i ∉ Set.range h.1}

def snoc (h : Record S V C t) (i : Free h) (e : Event V C) : Record S V C (t+1) :=
  (⟨Fin.snoc h.1 i.val, by
    intro r k
    induction r using Fin.lastCases <;> induction k using Fin.lastCases
    · simp
    · simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact fun he => (i.property ⟨_,he.symm⟩).elim
    · simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact fun he => (i.property ⟨_,he⟩).elim
    · simp only [Fin.snoc_castSucc]
      exact fun he => congrArg Fin.castSucc (h.1.injective he)⟩, Fin.snoc h.2 e)

def beforeLast (h : Record S V C (t+1)) : Record S V C t :=
  (⟨fun j => h.1 j.castSucc, h.1.injective.comp (Fin.castSucc_injective t)⟩, Fin.init h.2)

def lastSite (h : Record S V C (t+1)) : Free (beforeLast h) :=
  ⟨h.1 (Fin.last t), by
    rintro ⟨a,ha⟩
    have he := h.1.injective (show h.1 a.castSucc = h.1 (Fin.last t) from ha)
    exact Fin.castSucc_ne_last a he⟩

@[simp] lemma prefix_snoc (h : Record S V C t) (i : Free h) (e : Event V C) :
    beforeLast (snoc h i e) = h := by
  ext <;> simp [beforeLast,snoc]
  exact Fin.snoc_castSucc (α := fun _ : Fin (t+1) => S) i.val h.1 _

private lemma pair_eq {h k : Record S V C t} {a : Free h} {b : Free k} {e f : Event V C}
    (hh : h = k) (ha : a.val = b.val) (he : e = f) :
    (⟨h,a,e⟩ : Σ h : Record S V C t, Free h × Event V C) = ⟨k,b,f⟩ := by
  subst k
  rw [Subtype.ext ha, he]

def snocEquiv : (Σ h : Record S V C t, Free h × Event V C) ≃ Record S V C (t+1) where
  toFun p := snoc p.1 p.2.1 p.2.2
  invFun h := ⟨beforeLast h,lastSite h,h.2 (Fin.last t)⟩
  left_inv := by
    rintro ⟨h,i,e⟩
    exact pair_eq (prefix_snoc h i e)
      (Fin.snoc_last (α := fun _ : Fin (t+1) => S) i.val h.1) (by simp [snoc])
  right_inv := by
    intro h
    ext k <;> induction k using Fin.lastCases <;> simp [beforeLast,snoc,lastSite]

variable [Fintype S] [Fintype V] [Fintype C]

omit [Fintype V] [Fintype C] in
lemma free_card (h : Record S V C t) : Fintype.card (Free h) = Fintype.card S - t := by
  rw [Fintype.card_subtype_compl]
  rw [← Fintype.card_congr (Equiv.ofInjective h.1 h.1.injective), Fintype.card_fin]

lemma sum_snoc (f : Record S V C (t+1) → ℝ) :
    ∑ k, f k = ∑ h : Record S V C t, ∑ i : Free h, ∑ e, f (snoc h i e) := by
  rw [← snocEquiv.sum_comp, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rfl

namespace Frame
variable [DecidableEq V] [DecidableEq C]
  (A : Frame V C) (d : C) (j : S ↪ V) (F : (V → C) → ℝ)

def endFrame (h : Record S V C t) := A.finish d (schedule j h) h.2
def endMean (h : Record S V C t) := A.mean d (schedule j h) h.2 F
def eventMass (i : V) (e : Event V C) := finE A.space (A.prob i e)

private lemma tail_snoc {X : Type*} (a : Fin (t+1) → X) (x : X) :
    Fin.tail (α := fun _ : Fin (t+2) => X) (Fin.snoc a x) =
      Fin.snoc (α := fun _ : Fin (t+1) => X) (Fin.tail a) x := by
  funext k
  induction k using Fin.lastCases
  · simp [Fin.tail_def]
  · simp only [Fin.tail_def,Fin.succ_castSucc,Fin.snoc_castSucc]

private lemma snoc_first {X : Type*} (a : Fin (t+1) → X) (x : X) :
    Fin.snoc (α := fun _ : Fin (t+2) => X) a x 0 = a 0 :=
  Fin.snoc_castSucc (α := fun _ : Fin (t+2) => X) x a 0

omit [Fintype S] in
lemma append_step (a : Fin t → V) (y : Trace V C t) (i : V) (e : Event V C) :
    A.finish d (Fin.snoc a i) (Fin.snoc y e) = (A.finish d a y).next i d e ∧
    A.mean d (Fin.snoc a i) (Fin.snoc y e) F =
      (A.finish d a y).update i e (A.mean d a y F) ∧
    ∀ σ, A.path d (Fin.snoc a i) (Fin.snoc y e) σ =
      A.path d a y σ * (A.finish d a y).prob i e (project d a y σ) := by
  induction t generalizing A F with
  | zero => simp [Fin.snoc_zero,finish,mean,path,project]
  | succ n ih =>
    obtain ⟨hf,hm,hp⟩ := ih (A.next (a 0) d (y 0)) (A.update (a 0) (y 0) F)
      (Fin.tail a) (Fin.tail y)
    rw [finish,snoc_first,snoc_first,tail_snoc,tail_snoc,mean,snoc_first,snoc_first,
      tail_snoc,tail_snoc]
    refine ⟨hf,hm,fun σ => ?_⟩
    rw [path,snoc_first,snoc_first,tail_snoc,tail_snoc,hp,path,project,finish,mul_assoc]

variable (h : Record S V C t) (i : Free h) (e : Event V C)

omit [Fintype S] [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] in
lemma schedule_snoc :
    schedule j (snoc h i e) = Fin.snoc (schedule j h) (j i.val) := by
  funext k
  change j (Fin.snoc (α := fun _ : Fin (t+1) => S) h.1 i.val k) = _
  induction k using Fin.lastCases <;> simp [schedule]

omit [Fintype S] in
lemma endFrame_snoc :
    A.endFrame d j (snoc h i e) = (A.endFrame d j h).next (j i.val) d e := by
  unfold endFrame
  rw [schedule_snoc]
  exact (A.append_step d (fun _ => 0) (schedule j h) h.2 _ _).1

omit [Fintype S] in
lemma endMean_snoc :
    A.endMean d j F (snoc h i e) = (A.endFrame d j h).update (j i.val) e (A.endMean d j F h) := by
  unfold endMean
  rw [schedule_snoc]
  exact (A.append_step d F (schedule j h) h.2 _ _).2.1

omit [Fintype S] in
lemma mass_snoc :
    A.mass d (schedule j (snoc h i e)) (snoc h i e).2 =
      A.mass d (schedule j h) h.2 * (A.endFrame d j h).eventMass (j i.val) e := by
  rw [schedule_snoc]
  change finE _ (A.path d _ (Fin.snoc h.2 e)) = _
  rw [funext (A.append_step d (fun _ => 0) (schedule j h) h.2 (j i.val) e).2.2]
  exact A.posterior d _ _ _

lemma ord_snoc (ht : t < Fintype.card S) :
    ((Fintype.card S : ℝ) - t) * A.ord d j (snoc h i e) =
      A.ord d j h * (A.endFrame d j h).eventMass (j i.val) e := by
  rw [ord,ord,mass_snoc,Endpoint.Order.tuple_ratio S ht]
  ring

end Frame
end Endpoint.History
