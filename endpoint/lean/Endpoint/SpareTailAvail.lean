import Endpoint.SpareTailPool
import Endpoint.OrderMarkedTail

/-! # Available colors before the neighborhood cap is exceeded -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C)

open Erasure ReportLaw

private lemma live_avail {i v : V} {e : Event V C}
    (hσ : σ ∈ A.space) (h : A.prob i e σ ≠ 0) (hv : (A.next i d e).live v) :
    availCard A.graph A.palette σ v ≤
      availCard (A.next i d e).graph (A.next i d e).palette (outcome i d e σ) v +
        if A.graph.Adj v i then 1 else 0 := by
  cases e with
  | none => exact Nat.le_add_right _ _
  | some y =>
    have hi : A.live i := by by_contra hn; simp [prob,hn] at h
    simp only [prob,if_pos hi] at h
    rw [next] at hv ⊢
    split
    · rename_i he
      rw [dif_pos he] at hv
      have hsub (c : C) (hc : c ∈ avail A.graph A.palette σ v)
          (ht : realTests A.graph i y v c = true) :
          c ∈ avail (A.erase i d y he.2).graph (A.erase i d y he.2).palette
            (outcome i d (some y) σ) v := by
        obtain ⟨hL,hc'⟩ := mem_filter.mp hc
        apply mem_filter.mpr
        refine ⟨?_,fun u hu => ?_⟩
        · simp [erase,lists,hv.2.1,hL,ht]
        · simpa [outcome,Erasure.project,recolor,hu.2.2] using hc' u hu.1
      by_cases ha : A.graph.Adj i v
      · rw [if_pos ha.symm]
        have hm := movable_survivor (A.original i) (A.memo i) A.graph A.palette i h ha (hv.2.2 ha)
        obtain ⟨b,hb⟩ : ∃ b, ∀ c : C, c ≠ b → realTests A.graph i y v c = true := by
          cases hh : tests y v with
          | any => exact ⟨d,fun c _ => by simp [realTests,ha,hh,Test.check]⟩
          | forbid b => exact ⟨b,fun c hc => by simp [realTests,ha,hh,Test.check,hc]⟩
          | empty | require => simp [hh,Test.movable] at hm
        have hle := card_le_card (show (avail A.graph A.palette σ v).erase b ⊆ _ from
          fun c hc => hsub c (mem_erase.mp hc).2 (hb c (mem_erase.mp hc).1))
        unfold availCard
        by_cases hb : b ∈ avail A.graph A.palette σ v
        · rw [card_erase_of_mem hb] at hle
          omega
        · rw [erase_eq_of_notMem hb] at hle
          omega
      · rw [if_neg (mt SimpleGraph.Adj.symm ha),add_zero]
        exact card_le_card fun c hc => hsub c hc (by simp [realTests,ha])
    · rename_i hn
      exact (hn ⟨hi,σ,hσ,h⟩).elim

variable [DecidableEq S]

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype S] in
lemma selected_snoc (h : Record S V C t) (i : Free h) (e : Event V C) :
    Order.selected (snoc h i e).1 = insert i.val (Order.selected h.1) := by
  ext z
  simp only [Order.selected,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨k,rfl⟩
    induction k using Fin.lastCases
    · exact .inl (Fin.snoc_last (α := fun _ : Fin (t+1) => S) i.val h.1)
    · rename_i k
      exact .inr ⟨k,(Fin.snoc_castSucc (α := fun _ : Fin (t+1) => S) i.val h.1 k).symm⟩
  · rintro (rfl | ⟨k,rfl⟩)
    · exact ⟨Fin.last _,Fin.snoc_last (α := fun _ : Fin (t+1) => S) i.val h.1⟩
    · exact ⟨k.castSucc,Fin.snoc_castSucc (α := fun _ : Fin (t+1) => S) i.val h.1 k⟩

omit [Fintype S] in
theorem small_prefix {D : ℝ} (h : Record S V C t) (i : Free h) (e : Event V C)
    (hs : Order.Small A.graph j D (Order.selected (snoc h i e).1)) :
    Order.Small A.graph j D (Order.selected h.1) := by
  rw [selected_snoc] at hs
  intro v
  exact le_trans (Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (Subset.refl _) (image_subset_image (subset_insert _ _))))) (hs v)

private lemma tail_append {X : Type*} (a : Fin (t+1) → X) (x : X) :
    Fin.tail (α := fun _ : Fin (t+2) => X) (Fin.snoc a x) =
      Fin.snoc (α := fun _ : Fin (t+1) => X) (Fin.tail a) x := by
  funext k
  induction k using Fin.lastCases
  · simp [Fin.tail_def]
  · simp only [Fin.tail_def,Fin.succ_castSucc,Fin.snoc_castSucc]
private lemma zero_append {X : Type*} (a : Fin (t+1) → X) (x : X) :
    Fin.snoc (α := fun _ : Fin (t+2) => X) a x 0 = a 0 :=
  Fin.snoc_castSucc (α := fun _ : Fin (t+2) => X) x a 0

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq S] [Fintype S] in
private lemma append_proj (a : Fin t → V) (y : Trace V C t) (i : V) (e : Event V C) :
    project d (Fin.snoc a i) (Fin.snoc y e) σ = outcome i d e (project d a y σ) := by
  induction t generalizing σ with
  | zero => simp [Fin.snoc_zero,project]
  | succ t ih =>
    rw [project,tail_append,tail_append,zero_append,zero_append,ih]
    rfl

theorem avail_history (h : Record S V C t) (hσ : σ ∈ A.space)
    (hp : A.joint d j h σ ≠ 0) (v : V) (hv : (A.endFrame d j h).live v) :
    availCard A.graph A.palette σ v ≤
      availCard (A.endFrame d j h).graph (A.endFrame d j h).palette
        (project d (schedule j h) h.2 σ) v +
        (A.graph.neighborFinset v ∩ (Order.selected h.1).image j).card := by
  induction t with
  | zero => exact Nat.le_add_right _ _
  | succ t ih =>
    obtain ⟨⟨z,i,e⟩,rfl⟩ := (snocEquiv (S := S) (V := V) (C := C) (t := t)).surjective h
    change (A.endFrame d j (snoc z i e)).live v at hv
    change A.joint d j (snoc z i e) σ ≠ 0 at hp
    change _ ≤ availCard (A.endFrame d j (snoc z i e)).graph
      (A.endFrame d j (snoc z i e)).palette (project d (schedule j (snoc z i e)) (Fin.snoc z.2 e) σ) v +
        (A.graph.neighborFinset v ∩ (Order.selected (snoc z i e).1).image j).card
    rw [endFrame_snoc] at hv
    rw [endFrame_snoc,schedule_snoc,append_proj,selected_snoc,image_insert]
    have ht : t < Fintype.card S := by
      simpa using Fintype.card_le_of_injective _ (snoc z i e).1.injective
    have hp' := mul_ne_zero (sub_pos.mpr (show (t:ℝ) < Fintype.card S by exact_mod_cast ht)).ne' hp
    rw [joint_snoc _ _ _ _ ht] at hp'
    have hv' := (A.endFrame d j z).live_before d hv
    have hh := ih z (left_ne_zero_of_mul hp') hv'
    have hh' := (A.endFrame d j z).live_avail d _
      (A.joint_forward d j σ z hσ (left_ne_zero_of_mul hp')) (right_ne_zero_of_mul hp') hv
    have hsub : A.graph.neighborFinset v ∩ (Order.selected z.1).image j ⊆
        A.graph.neighborFinset v ∩ insert (j i.val) ((Order.selected z.1).image j) :=
      inter_subset_inter (Subset.refl _) (subset_insert _ _)
    by_cases hi : (A.endFrame d j z).live (j i.val)
    case neg =>
      have hc := card_le_card hsub
      cases e with
      | none => exact hh.trans (Nat.add_le_add_left hc _)
      | some y => exact (right_ne_zero_of_mul hp' (by simp [prob,hi])).elim
    split at hh'
    · rename_i ha
      have hne : j i.val ∉ (Order.selected z.1).image j := by
        rintro hu
        obtain ⟨w,hw,he⟩ := mem_image.mp hu
        obtain ⟨k,_,hk⟩ := mem_image.mp hw
        exact i.property ⟨k,hk.trans (j.injective he)⟩
      have hcard := card_lt_card (show A.graph.neighborFinset v ∩ (Order.selected z.1).image j ⊂
          A.graph.neighborFinset v ∩ insert (j i.val) ((Order.selected z.1).image j) from
        ⟨hsub,fun hn => hne (mem_inter.mp (hn (mem_inter.mpr ⟨by simpa only [SimpleGraph.mem_neighborFinset] using (A.adj_end d j z hv' hi).mp ha, mem_insert_self ..⟩))).2⟩)
      omega
    · have := card_le_card hsub
      omega

end Endpoint.History.Frame
