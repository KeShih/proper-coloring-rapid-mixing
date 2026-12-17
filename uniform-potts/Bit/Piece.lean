import Bit.Block
/-! A valid partial coloring outside one side of a cut can be reused verbatim.
Two recursive calls suffice, independently of the size of the cut list. -/
open Finset Potts.Rotor
namespace Bit.Decision

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U D : Finset V} {r c : V} {x : V → Option ℕ} {L : V → Finset ℕ}

lemma glue_piece (hx : Hole G U L x c) (hc : c ∈ D)
    (sep : ∀ a ∈ D, ∀ b ∈ U, b ∉ D → G.Adj a b → a = c)
    (h : Colorable G D (pieceList G U D L x c)) : Colorable G U L := by
  obtain ⟨y,hl,hp⟩ := h
  have hr := hl c hc
  rw [pieceList,Function.update_self] at hr
  have ho (u : V) (hu : u ∈ U) (he : u ∉ D) :=
    hx.realize hu (show u ≠ c from fun h => he (h.symm ▸ hc))
  have ha (u : V) (hu : u ∈ U) (he : u ∉ D) (hcu : G.Adj c u) :
      (x u).getD 0 ≠ y c := by
    intro hh
    exact (mem_filter.mp hr).2 u (mem_nbr.mpr ⟨hu,hcu⟩) he
      ((ho u hu he).2.trans (congrArg some hh))
  refine ⟨fun i => if i ∈ D then y i else (x i).getD 0,fun u hu => ?_,
    fun u hu v hv huv => ?_⟩
  · dsimp only
    by_cases h : u ∈ D
    · rw [if_pos h]
      by_cases h' : u = c
      · subst u
        exact (mem_filter.mp hr).1
      simpa only [pieceList,Function.update_of_ne h'] using hl u h
    rw [if_neg h]
    exact (ho u hu h).1
  · dsimp only
    by_cases h1 : u ∈ D <;> by_cases h2 : v ∈ D
    · rw [if_pos h1,if_pos h2]
      exact hp _ h1 _ h2 huv
    · rw [if_pos h1,if_neg h2]
      have h := sep u h1 v hv h2 huv
      subst u
      exact (ha v hv h2 huv).symm
    · rw [if_neg h1,if_pos h2]
      have h := sep v h2 u hu h1 huv.symm
      subst v
      exact ha u hu h1 huv.symm
    · rw [if_neg h1,if_neg h2]
      intro h
      exact hx.proper _ hu _ hv huv _ (ho u hu h1).2
        ((ho v hv h2).2.trans (congrArg some h.symm))

lemma split_correct (s : CutSplit G U r) (hd : DegList G U L) (hx : Hole G U L x s.c) :
    Colorable G U L ↔ Fill G U L x s.c ∨
      Colorable G s.U1 (pieceList G U s.U1 L x s.c) ∨
      Colorable G s.U2 (pieceList G U s.U2 L x s.c) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra hn
    push Not at hn
    obtain ⟨hf,h1,h2⟩ := hn
    have hinj := (sat (hd s.c hx.root) hf).2
    refine not_colorable_glue s.hsub1 s.hsub2 s.hc1
      (fun v _ hv => by simp only [pieceList, Function.update_of_ne hv])
      (fun v _ hv => by simp only [pieceList, Function.update_of_ne hv]) ?_ h1 h2 h
    intro k hk
    simp only [pieceList, Function.update_self, mem_union, mem_filter]
    by_contra hn
    push Not at hn
    obtain ⟨u,hu,ha,hx1⟩ := hn.1 hk
    obtain ⟨v,hv,hb,hx2⟩ := hn.2 hk
    have h : u = v := hinj hu hv (hx1.trans hx2.symm)
    subst v
    exact (s.hcover _ (mem_nbr.mp hu).1).elim ha hb
  · rcases h with h|h|h
    · exact hx.fill h
    · exact glue_piece hx s.hc1 s.hsep1 h
    · exact glue_piece hx s.hc2 s.hsep2 h

end Bit.Decision
