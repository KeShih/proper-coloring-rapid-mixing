import Potts.Rotor.Test
/-! Partial colorings with one hole give local certificates for the zero test. -/
open Finset Potts.Rotor
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    {L : V → Finset ℕ} {x : V → Option ℕ} {r i j : V}

structure Hole (G : SimpleGraph V) (U : Finset V) (L : V → Finset ℕ)
    (x : V → Option ℕ) (r : V) : Prop where
  root : r ∈ U
  empty : x r = none
  allowed : ∀ v ∈ U, v ≠ r → ∃ k ∈ L v, x v = some k
  proper : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ k, x u = some k → x v ≠ some k

lemma greedy_hole (hc : ConnIn G U) (hr : r ∈ U) (hd : DegList G U L) :
    Hole G U L (greedy G U L r) r := by
  obtain ⟨ha,_,hb,hp⟩ := greedy_spec hc hr hd
  exact ⟨hr,ha,hb,hp⟩

lemma Hole.realize (hx : Hole G U L x r) (hi : i ∈ U) (hir : i ≠ r) :
    (x i).getD 0 ∈ L i ∧ x i = some ((x i).getD 0) := by
  obtain ⟨k,hk,he⟩ := hx.allowed i hi hir
  simp [he,hk]

lemma Hole.fill (hx : Hole G U L x r) (hf : Fill G U L x r) : Colorable G U L := by
  obtain ⟨a,ha,hp⟩ := hf
  let y := fun i => (x i).getD a
  have he (i : V) (hi : i ∈ U) (hir : i ≠ r) : y i ∈ L i ∧ x i = some (y i) := by
    obtain ⟨k,hk,h⟩ := hx.allowed i hi hir
    simp [y,h,hk]
  have hyr : y r = a := by simp [y,hx.empty]
  refine ⟨y,fun i hi => ?_,fun i hi j hj hij h => ?_⟩
  · by_cases h : i = r
    · rwa [h,hyr]
    · exact (he i hi h).1
  · by_cases hir : i = r
    · subst i
      exact hp _ (mem_nbr.mpr ⟨hj,hij⟩) ((he j hj hij.ne.symm).2.trans
        (congrArg some (h.symm.trans hyr)))
    by_cases hjr : j = r
    · subst j
      exact hp _ (mem_nbr.mpr ⟨hi,hij.symm⟩) ((he i hi hir).2.trans
        (congrArg some (h.trans hyr)))
    exact hx.proper _ hi _ hj hij _ (he i hi hir).2 ((he j hj hjr).2.trans
      (congrArg some h.symm))

lemma Hole.move (hx : Hole G U L x r) (hd : DegList G U L)
    (hf : ¬ Fill G U L x r) (hi : i ∈ U) (hr : G.Adj r i) :
    Hole G U L (x ∘ Equiv.swap r i) i := by
  have hm : i ∈ nbr G U r := mem_nbr.mpr ⟨hi,hr⟩
  have hinj := (sat (hd r hx.root) hf).2
  have hr' : (x ∘ Equiv.swap r i) r = x i := by simp
  have hi' : (x ∘ Equiv.swap r i) i = none := by simp [hx.empty]
  have ho (v : V) (hrv : v ≠ r) (hiv : v ≠ i) :
      (x ∘ Equiv.swap r i) v = x v := by simp [Equiv.swap_apply_of_ne_of_ne hrv hiv]
  refine ⟨hi,hi',fun v hv hvi => ?_,fun u hu v hv huv k hku hkv => ?_⟩
  · by_cases h : v = r
    · subst v
      rw [hr']
      exact sat_mem (hd r hx.root) hf hm
    · rw [ho v h hvi]
      exact hx.allowed v hv h
  · have hui : u ≠ i := fun he => by rw [he,hi'] at hku; contradiction
    have hvi : v ≠ i := fun he => by rw [he,hi'] at hkv; contradiction
    by_cases hur : u = r
    · subst u
      rw [hr'] at hku
      rw [ho v huv.ne.symm hvi] at hkv
      exact hvi (hinj (mem_nbr.mpr ⟨hv,huv⟩) hm (hkv.trans hku.symm))
    rw [ho u hur hui] at hku
    by_cases hvr : v = r
    · subst v
      rw [hr'] at hkv
      exact hui (hinj (mem_nbr.mpr ⟨hu,huv.symm⟩) hm (hku.trans hkv.symm))
    rw [ho v hvr hvi] at hkv
    exact hx.proper _ hu _ hv huv _ hku hkv

lemma Hole.blocked (hd : DegList G U L) (hn : ¬ Colorable G U L) (hx : Hole G U L x r)
    {w : List V} {v : V} (hw : IsWalk G U w r v) : Fails G U L x w := by
  induction w generalizing r x with
  | nil => exact False.elim (hw.ne_nil rfl)
  | cons a t ih =>
    have har : a = r := by simpa using hw.1
    subst a
    have hf : ¬ Fill G U L x r := fun h => hn (hx.fill h)
    cases t with
    | nil => exact hf
    | cons b t =>
      have h := List.isChain_cons_cons.mp hw.2.2.1
      have hb : b ∈ U := hw.2.2.2 b (by simp)
      refine ⟨hf,ih (hx.move hd hf hb h.1) ⟨rfl,?_,h.2,?_⟩⟩
      · simpa only [List.getLast?_cons_cons] using hw.2.1
      · exact fun j hj => hw.2.2.2 j (List.mem_cons_of_mem _ hj)

/-- A witness guarantees a coloring. It is never searched for by the decision algorithm. -/
lemma colorable_of_wit (hc : ConnIn G U) (hd : DegList G U L) (hr : r ∈ U)
    (hw : Wit G U) : Colorable G U L := by
  by_contra hn
  have h : Wit G U ∧ ConnIn G U ∧ r ∈ U := ⟨hw,hc,hr⟩
  let d := Classical.choice (exists_witData hw hc hr)
  obtain ⟨w,hw',hf⟩ := wit_trials d.cfg hd d.route.2.1 (greedy G U L r)
  have hm : w ∈ rotorWalks G U r := by
    rw [rotorWalks,dif_pos h]
    exact hw'
  obtain ⟨⟨b,hb⟩,_⟩ := rotorWalks_walk hc hr w hm
  exact hf (Hole.blocked hd hn (greedy_hole hc hr hd) hb)

end Bit.Decision
