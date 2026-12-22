import Bit.Hole
/-! A cut-free block only needs a clique check and a two-color fill check.
All other cases are decided by the structural theorem and the spare condition. -/
open Finset Potts.Rotor
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {i j r : V} {x : V → Option ℕ} {L : V → Finset ℕ}

omit [DecidableRel G.Adj] in
lemma along {P : V → Prop} (hc : ConnIn G U) (hi : i ∈ U) (hp : P i)
    (step : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → P i → P j) : ∀ j ∈ U, P j := by
  intro j hj
  obtain ⟨p,h⟩ := hc _ hi _ hj
  clear hc
  induction p generalizing i with
  | nil => exact False.elim (h.ne_nil rfl)
  | cons a t ih =>
    have ea : a = i := by simpa using h.1
    subst a
    cases t with
    | nil =>
      have he : i = j := by simpa using h.2.1
      rwa [← he]
    | cons b t =>
      have hb : b ∈ U := h.2.2.2 b (by simp)
      obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h.2.2.1
      exact ih hb (step _ hi _ hb h1 hp) ⟨rfl,by simpa only [List.getLast?_cons_cons] using h.2.1,
        h2,fun _ h' => h.2.2.2 _ (List.mem_cons_of_mem _ h')⟩

lemma unequal (hd : DegList G U L) (hc : NoCut G U)
    (hi : i ∈ U) (hj : j ∈ U) (hij : G.Adj i j) {a : ℕ} (ha : a ∈ L i) (ha' : a ∉ L j) :
    Colorable G U L := by
  let M := fun u => if G.Adj i u then (L u).erase a else L u
  have hN (u : V) : nbr G (U.erase i) u = (nbr G U u).erase i := by
    ext
    simp only [mem_nbr,mem_erase,and_assoc]
  have hm : DegList G (U.erase i) M := by
    intro u hu
    have h := hd _ (mem_of_mem_erase hu)
    rw [hN]
    by_cases h1 : G.Adj i u
    · have h2 := card_erase_add_one (mem_nbr.mpr ⟨hi,h1.symm⟩)
      simp only [M,if_pos h1]
      by_cases h2' : a ∈ L u
      · have h3 := card_erase_add_one h2'
        omega
      rw [erase_eq_of_notMem h2']
      omega
    · simpa only [M,if_neg h1] using (show ((nbr G U u).erase i).card ≤ (nbr G U u).card from card_erase_le).trans h
  have hlt : (nbr G (U.erase i) j).card < (M j).card := by
    simp only [M,if_pos hij,erase_eq_of_notMem ha',hN]
    exact lt_of_lt_of_le (card_erase_lt_of_mem (mem_nbr.mpr ⟨hi,hij.symm⟩)) (hd _ hj)
  obtain ⟨y,hy,hy'⟩ := colorable_of_strict (hc i hi) hm (mem_erase.mpr ⟨hij.ne.symm,hj⟩) hlt
  have hn (v) (hv : v ∈ U) (hv' : v ≠ i) : y v ∈ L v ∧ (G.Adj i v → y v ≠ a) := by
    have h := hy v (mem_erase.mpr ⟨hv',hv⟩)
    by_cases he : G.Adj i v
    · rw [show M v = _ from if_pos he] at h
      exact ⟨mem_of_mem_erase h,fun _ => (mem_erase.mp h).1⟩
    · exact ⟨by simpa [M,he] using h,fun h => (he h).elim⟩
  refine ⟨Function.update y i a,fun v hv => ?_,fun u hu v hv huv => ?_⟩
  · by_cases he : v = i
    · simpa [he] using ha
    rw [Function.update_of_ne he]
    exact (hn v hv he).1
  · by_cases hu' : u = i
    · subst u
      rw [Function.update_self,Function.update_of_ne huv.ne.symm]
      exact ((hn _ hv huv.ne.symm).2 huv).symm
    rw [Function.update_of_ne hu']
    by_cases hv' : v = i
    · subst v
      rw [Function.update_self]
      exact (hn _ hu hu').2 huv.symm
    rw [Function.update_of_ne hv']
    exact hy' _ (mem_erase.mpr ⟨hu',hu⟩) _ (mem_erase.mpr ⟨hv',hv⟩) huv

lemma uniform_of_failure (hd : DegList G U L) (hc : ConnIn G U) (hk : NoCut G U)
    (hr : r ∈ U) (hf : ¬ Colorable G U L) : ∀ v ∈ U, L v = L r := by
  refine along (P := fun i => L i = L r) hc hr rfl ?_
  intro i hi j hj hij h
  refine Eq.trans (Finset.Subset.antisymm ?_ ?_) h
  · exact fun a ha => Classical.byContradiction fun hn => hf (unequal hd hk hj hi hij.symm ha hn)
  · exact fun a ha => Classical.byContradiction fun hn => hf (unequal hd hk hi hj hij ha hn)

lemma small_fill (hx : Hole G U L x r) (hk : NoCut G U)
    (he : ∀ i ∈ U, L i = L r) (hs : (L r).card ≤ 2) (h : Colorable G U L) :
    Fill G U L x r := by
  obtain ⟨y,hy,hy'⟩ := h
  have hyL (i) (hi : i ∈ U) : y i ∈ L r := he _ hi ▸ hy _ hi
  rcases (U.erase r).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · exact ⟨y r,hy r hx.root,fun u hu => by
      have hm : u ∈ U.erase r := mem_erase.mpr
        ⟨(mem_nbr.mp hu).2.ne.symm,(mem_nbr.mp hu).1⟩
      rw [h0] at hm
      exact (notMem_empty _ hm).elim⟩
  let z := fun u => (x u).getD 0
  have hz (j) (hj : j ∈ U.erase r) : z j ∈ L r ∧ x j = some (z j) := by
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    rw [← he j hj]
    exact hx.realize hj hj'
  let θ := Equiv.swap (y i) (z i)
  have hθ (u) (hu : u ∈ U) : θ (y u) ∈ L r := by
    by_cases h : y u = y i
    · simpa [θ,h] using (hz i hi).1
    by_cases h' : y u = z i
    · simpa [θ,h'] using hyL i (mem_of_mem_erase hi)
    rw [show θ (y u) = y u from Equiv.swap_apply_of_ne_of_ne h h']
    exact hyL u hu
  have hmatch : ∀ u ∈ U.erase r, θ (y u) = z u := by
    refine along (P := fun u => θ (y u) = z u) (hk r hx.root) hi (by simp [θ]) ?_
    intro a ha b hb hab hea
    have ha' := mem_of_mem_erase ha
    have hb' := mem_of_mem_erase hb
    have hneq : θ (y b) ≠ z a := by
      rw [← hea]
      exact θ.injective.ne (hy' _ hb' _ ha' hab.symm)
    have hneq' : z b ≠ z a := by
      intro h'
      exact hx.proper _ ha' _ hb' hab _ (hz a ha).2 ((hz b hb).2.trans (congrArg some h'))
    have hcard : ((L r).erase (z a)).card ≤ 1 := by
      have := card_erase_add_one (hz a ha).1
      omega
    exact card_le_one.mp hcard _ (mem_erase.mpr ⟨hneq,hθ _ hb'⟩)
      _ (mem_erase.mpr ⟨hneq',(hz b hb).1⟩)
  refine ⟨θ (y r),hθ _ hx.root,fun j hj hj' => ?_⟩
  obtain ⟨hj,h⟩ := mem_nbr.mp hj
  have he' := mem_erase.mpr ⟨h.ne.symm,hj⟩
  exact hy' _ hj _ hx.root h.symm (θ.injective ((hmatch _ he').trans
    (Option.some.inj ((hz _ he').2.symm.trans hj'))))

end Bit.Decision
