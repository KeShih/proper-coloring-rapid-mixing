import Bit.NoCut
/-! Certification of the final block decision by elementary tests. -/
open Finset Potts.Rotor
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {r : V} {x : V → Option ℕ} {L : V → Finset ℕ}

lemma cycle_small {c : List V} (hc : IndCyc G c) (hcov : ∀ u, u ∈ U ↔ u ∈ c)
    (hr : r ∈ U) : (nbr G U r).card ≤ 2 := by
  obtain ⟨p,hp,head,hm,_,_⟩ := hc.exists_rotate ((hcov _).mp hr)
  have hp3 := hp.three
  have h0 : p[0]'(by omega) = r := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at head
    exact Option.some.inj head
  have hs : nbr G U r ⊆ {p[1]'(by omega),p[p.length-1]'(by omega)} := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_nbr.mp hj
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mpr ((hcov _).mp hj))
    rw [← h0,hp.adj] at he
    simp only [CycAdj] at he
    rcases (show k = 1 ∨ k = p.length-1 by omega) with h|h
    · exact mem_insert.mpr (Or.inl (by simp [h]))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by simp [h])))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

lemma clique_fail (hx : Hole G U L x r) (hd : DegList G U L) (hc : IsCliqueOn G U)
    (he : ∀ i ∈ U, L i = L r) (hf : ¬ Fill G U L x r) :
    ¬ Colorable G U L := by
  rintro ⟨y,hy,hp⟩
  have h1 : U.image y ⊆ L r := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    rw [← he v hv]
    exact hy v hv
  have h2 : Set.InjOn y U :=
    fun i hi j hj e => Classical.byContradiction fun h => hp _ hi _ hj (hc _ hi _ hj h) e
  have h3 := card_le_card h1
  rw [card_image_of_injOn h2] at h3
  have hs : nbr G U r ⊆ U.erase r :=
    fun i hi => mem_erase.mpr ⟨(mem_nbr.mp hi).2.ne.symm,(mem_nbr.mp hi).1⟩
  have hh : ((L r).image some).card = (L r).card :=
    card_image_of_injective _ (Option.some_injective _)
  rw [← (sat (hd _ hx.root) hf).1] at hh
  exact (not_le.mpr (card_erase_lt_of_mem hx.root)) (h3.trans
    (hh.ge.trans (card_image_le.trans (card_le_card hs))))

lemma big_colorable (hc : ConnIn G U) (hk : NoCut G U) (hd : DegList G U L)
    (hr : r ∈ U) (hbig : 2 < (L r).card) (hn : ¬ IsCliqueOn G U) :
    Colorable G U L := by
  by_contra hf
  have hmin : 3 ≤ (nbr G U r).card := hbig.trans_le
    (le_of_not_gt (fun h => hf (colorable_of_strict hc hd hr h)))
  have hcard : 3 ≤ U.card := le_trans hmin (card_le_card (filter_subset _ _))
  rcases block_structure hc hk hcard (fun hw => hf (colorable_of_wit hc hd hr hw)) with
    h|⟨c,hc',hm⟩
  · exact hn h
  · have h := cycle_small hc' hm hr
    omega

def Accept (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (L : V → Finset ℕ) (x : V → Option ℕ) (r : V) : Prop :=
  (∃ i ∈ U, L i ≠ L r) ∨ Fill G U L x r ∨
    (2 < (L r).card ∧ ¬ IsCliqueOn G U)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (L : V → Finset ℕ) (x : V → Option ℕ) (r : V) :
    Decidable (Accept G U L x r) := by
  unfold Accept Fill IsCliqueOn
  infer_instance

lemma block (hc : ConnIn G U) (hk : NoCut G U) (hd : DegList G U L) (hx : Hole G U L x r) :
    Accept G U L x r ↔ Colorable G U L := by
  constructor
  · rintro (⟨i,hi,h⟩|hf|⟨hbig,hcl⟩)
    · by_contra hn
      exact h (uniform_of_failure hd hc hk hx.root hn i hi)
    · exact hx.fill hf
    · exact big_colorable hc hk hd hx.root hbig hcl
  · intro h
    by_contra hn
    unfold Accept at hn
    push Not at hn
    obtain ⟨he,hf,hk'⟩ := hn
    rcases le_or_gt (L r).card 2 with hs | hs
    · exact hf (small_fill hx hk he hs h)
    · exact clique_fail hx hd (hk' hs) he hf h

end Bit.Decision
