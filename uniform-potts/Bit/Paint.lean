import Bit.Reach
/-! Concrete greedy construction. We use the argument in Potts.Rotor.Greedy
with bounded searches, an input ordering and the least available color. -/
open Finset Potts.Rotor
namespace Bit.Decision
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (L : V → Finset ℕ)

def distance (r v : V) : ℕ :=
  let A := (range U.card).filter (fun n => v ∈ ball G U r n)
  if h : A.Nonempty then A.min' h else 0

def leastFree (x : V → Option ℕ) (v : V) : Option ℕ :=
  let A := (L v).filter (fun k => ∀ u ∈ nbr G U v, x u ≠ some k)
  if h : A.Nonempty then some (A.min' h) else none

def colorSeq : List V → (V → Option ℕ) → V → Option ℕ
  | [], x => x
  | v :: t, x => colorSeq t (Function.update x v (leastFree G U L x v))

def order (vs : List V) (r : V) : List V :=
  (vs.filter (· ∈ U.erase r)).mergeSort (fun a b => decide (distance G U r b ≤ distance G U r a))

def paint (vs : List V) (r : V) :=
  colorSeq G U L (order G U vs r) (fun _ => none)

variable {G U L} {vs : List V} {r v : V}

lemma distance_eq (hc : ConnIn G U) (hr : r ∈ U) (hv : v ∈ U) :
    distance G U r v = distIn G U r v := by
  obtain ⟨p,hp,he⟩ := exists_walk_distIn (hc r hr v hv)
  obtain ⟨q,hq,_,hl⟩ := exists_path hp
  let A := (range U.card).filter (fun n => v ∈ ball G U r n)
  have hm : distIn G U r v ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr ((distIn_le hq).trans hl),?_⟩
    have h := walk_ball hp.reverse
    rwa [List.length_reverse, he, Nat.add_sub_cancel] at h
  have hne : A.Nonempty := ⟨_,hm⟩
  unfold distance
  dsimp only
  rw [dif_pos hne]
  refine le_antisymm (A.min'_le _ hm) ?_
  obtain ⟨w,hw,hle⟩ := ball_walk (mem_filter.mp (A.min'_mem hne)).2
  apply Nat.le_of_succ_le_succ
  exact (distIn_le hw.reverse).trans (by simpa using hle)

theorem leastFree_spec {x : V → Option ℕ} {v : V} (hf : Fill G U L x v) :
    ∃ k ∈ L v, leastFree G U L x v = some k ∧ ∀ u ∈ nbr G U v, x u ≠ some k := by
  obtain ⟨c, hc, hcf⟩ := hf
  have hne : ((L v).filter (fun k => ∀ u ∈ nbr G U v, x u ≠ some k)).Nonempty :=
    ⟨c, mem_filter.mpr ⟨hc, hcf⟩⟩
  have hspec := mem_filter.mp (Finset.min'_mem _ hne)
  refine ⟨(Finset.min' _ hne), hspec.1, ?_, hspec.2⟩
  unfold leastFree
  rw [dif_pos hne]

theorem colorSeq_spec (hd : DegList G U L) (d : V → ℕ) :
    ∀ (l : List V) (x : V → Option ℕ),
      l.Pairwise (fun a b => d b ≤ d a) → l.Nodup → (∀ v ∈ l, v ∈ U) →
      (∀ v k, x v = some k → k ∈ L v) →
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k, x a = some k → x b ≠ some k) →
      (∀ v ∈ l, x v = none) →
      (∀ v ∈ l, ∃ u ∈ nbr G U v, d u < d v ∧ x u = none) →
      (∀ v k, colorSeq G U L l x v = some k → k ∈ L v) ∧
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k, colorSeq G U L l x a = some k →
        colorSeq G U L l x b ≠ some k) ∧
      (∀ v ∈ l, colorSeq G U L l x v ≠ none) ∧
      (∀ u, u ∉ l → colorSeq G U L l x u = x u) := by
  intro l
  induction l with
  | nil =>
    intro x _ _ _ hL hp _ _
    exact ⟨hL, hp, by simp, fun _ _ => rfl⟩
  | cons v t ih =>
    intro x hpw hnd hU hL hp hnone hpred
    have hpw' := List.pairwise_cons.mp hpw
    have hnd' := List.nodup_cons.mp hnd
    have hvU : v ∈ U := hU v (List.mem_cons_self ..)
    obtain ⟨u, hu, -, hxu⟩ := hpred v (List.mem_cons_self ..)
    obtain ⟨k, hk, hleastFree, havoid⟩ := leastFree_spec (fill_of_blank_nbr (hd v hvU) hu hxu)
    have hstep : colorSeq G U L (v :: t) x = colorSeq G U L t (Function.update x v (some k)) := by
      simp only [colorSeq, hleastFree]
    set x' := Function.update x v (some k) with hx'
    have hL' : ∀ w k', x' w = some k' → k' ∈ L w := by
      intro w k' hw
      by_cases hwv : w = v
      · subst hwv
        simp [hx'] at hw
        exact hw ▸ hk
      · rw [hx', Function.update_of_ne hwv] at hw
        exact hL w k' hw
    have hp' : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k', x' a = some k' → x' b ≠ some k' := by
      intro a ha b hb hab k' hxa hxb
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := fun h => hab.ne h.symm
        rw [hx', Function.update_self] at hxa
        rw [hx', Function.update_of_ne hbv] at hxb
        cases hxa
        exact havoid b (mem_nbr.mpr ⟨hb, hab⟩) hxb
      · by_cases hbv : b = v
        · subst hbv
          rw [hx', Function.update_self] at hxb
          rw [hx', Function.update_of_ne hav] at hxa
          cases hxb
          exact havoid a (mem_nbr.mpr ⟨ha, hab.symm⟩) hxa
        · rw [hx', Function.update_of_ne hav] at hxa
          rw [hx', Function.update_of_ne hbv] at hxb
          exact hp a ha b hb hab k' hxa hxb
    have hnone' : ∀ w ∈ t, x' w = none := by
      intro w hw
      have hwv : w ≠ v := fun h => hnd'.1 (h ▸ hw)
      rw [hx', Function.update_of_ne hwv]
      exact hnone w (List.mem_cons_of_mem _ hw)
    have hpred' : ∀ w ∈ t, ∃ u ∈ nbr G U w, d u < d w ∧ x' u = none := by
      intro w hw
      obtain ⟨u, hu, hdu, hxu⟩ := hpred w (List.mem_cons_of_mem _ hw)
      have hdw := hpw'.1 w hw
      have huv : u ≠ v := by
        rintro rfl; omega
      refine ⟨u, hu, hdu, ?_⟩
      rw [hx', Function.update_of_ne huv]
      exact hxu
    obtain ⟨h1, h2, h3, h4⟩ := ih x' hpw'.2 hnd'.2 (fun w hw => hU w (List.mem_cons_of_mem _ hw))
      hL' hp' hnone' hpred'
    rw [hstep]
    refine ⟨h1, h2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [h4 w hnd'.1, hx', Function.update_self]
        simp
      · exact h3 w hw
    · intro w hw
      have hwt : w ∉ t := fun h => hw (List.mem_cons_of_mem _ h)
      have hwv : w ≠ v := fun h => hw (h ▸ List.mem_cons_self ..)
      rw [h4 w hwt, hx', Function.update_of_ne hwv]

theorem order_spec (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (r : V) :
    (order G U vs r).Pairwise (fun a b => distance G U r b ≤ distance G U r a) ∧
      (order G U vs r).Nodup ∧ ∀ v, v ∈ order G U vs r ↔ v ∈ U.erase r := by
  have hperm := List.mergeSort_perm (vs.filter (· ∈ U.erase r))
    (fun a b => decide (distance G U r b ≤ distance G U r a))
  refine ⟨?_, ?_, ?_⟩
  · have := List.pairwise_mergeSort
      (le := fun a b => decide (distance G U r b ≤ distance G U r a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (vs.filter (· ∈ U.erase r))
    exact this.imp (fun h => by simpa using h)
  · exact hperm.nodup_iff.mpr (hn.filter _)
  · intro v
    rw [order, hperm.mem_iff]
    simp [hv v]

/-- The greedy coloring colors `U - r`, leaves `r` and the outside blank,
and is proper on `G[U]`. -/
theorem paint_spec (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hconn : ConnIn G U) {r : V} (hr : r ∈ U) (hd : DegList G U L) :
    paint G U L vs r r = none ∧ (∀ v, v ∉ U → paint G U L vs r v = none) ∧
      (∀ v ∈ U, v ≠ r → ∃ k ∈ L v, paint G U L vs r v = some k) ∧
      ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ k, paint G U L vs r u = some k →
        paint G U L vs r v ≠ some k := by
  obtain ⟨hpw, hnd, hmem⟩ := order_spec (G := G) (U := U) hv hn r
  obtain ⟨h1, h2, h3, h4⟩ := colorSeq_spec (L := L) hd (distance G U r) (order G U vs r)
    (fun _ => none) hpw hnd (fun v hv => (mem_erase.mp ((hmem v).mp hv)).2) (by simp) (by simp)
    (fun _ _ => rfl)
    (fun v hv => by
      obtain ⟨hvr, hvU⟩ := mem_erase.mp ((hmem v).mp hv)
      obtain ⟨u, hu, hdu⟩ := exists_closer hconn hr hvU hvr
      rw [← distance_eq hconn hr hvU, ← distance_eq hconn hr (mem_nbr.mp hu).1] at hdu
      exact ⟨u, hu, hdu, rfl⟩)
  have hrl : r ∉ order G U vs r := fun h => (mem_erase.mp ((hmem r).mp h)).1 rfl
  refine ⟨h4 r hrl, fun v hv => h4 v (fun h => hv (mem_erase.mp ((hmem v).mp h)).2), ?_, h2⟩
  intro v hv hvr
  have hvl : v ∈ order G U vs r := (hmem v).mpr (mem_erase.mpr ⟨hvr, hv⟩)
  have hne := h3 v hvl
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨k, h1 v k hk, hk⟩


lemma painted (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hc : ConnIn G U)
    (hr : r ∈ U) (hd : DegList G U L) : Hole G U L (paint G U L vs r) r := by
  obtain ⟨ha,_,hb,hp⟩ := paint_spec hv hn hc hr hd
  exact ⟨hr,ha,hb,hp⟩
end Bit.Decision
