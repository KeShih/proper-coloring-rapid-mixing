import Bit.Reach

/-! Finding a cut by finite search. The construction of the two sides
adapts the separation argument in Potts.Rotor.Split. -/
open Finset Potts.Rotor
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)

def firstSide (c a : V) := insert c (reach G (U.erase c) a)
def secondSide (c a : V) :=
  let R := reach G (U.erase c) a
  insert c ((U.erase c).filter (fun u => u ∉ R))

def valid (p : V × V) : Bool := decide
  (p.1 ∈ U ∧ p.2 ∈ U.erase p.1 ∧ reach G (U.erase p.1) p.2 ≠ U.erase p.1)

def cut (vs : List V) := (vs.product vs).find? (valid G U)

variable {G U} {c a : V} {vs : List V}

lemma noCut (hv : ∀ i, i ∈ vs) (he : cut G U vs = none) : NoCut G U := by
  intro c hc a ha b hb
  have hn := List.find?_eq_none.mp he (c,a) (List.mem_product.mpr ⟨hv c,hv a⟩)
  have hr : reach G (U.erase c) a = U.erase c := by
    by_contra h
    simp [valid,hc,ha,h] at hn
  exact mem_reach.mp (hr.symm ▸ hb : b ∈ reach G (U.erase c) a)

lemma sides (hconn : ConnIn G U) (he : cut G U vs = some (c,a)) :
    ∃ s : CutSplit G U c, s.c = c ∧ s.U1 = firstSide G U c a ∧
      s.U2 = secondSide G U c a := by
  have hv := List.find?_some he
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨hcU,ha,hneq⟩ := hv
  let p0 := a
  have hp0 : p0 ∈ U.erase c := ha
  let R := reach G (U.erase c) a
  have hmemR : ∀ u, u ∈ R ↔ u ∈ U.erase c ∧ ∃ q, IsWalk G (U.erase c) q p0 u :=
    fun _ => ⟨fun h => ⟨reach_sub _ h,mem_reach.mp h⟩,fun h => mem_reach.mpr h.2⟩
  have hp0R : p0 ∈ R := (hmemR p0).mpr ⟨hp0, [p0], IsWalk.single hp0⟩
  have hcR : c ∉ R := fun h => (mem_erase.mp ((hmemR c).mp h).1).1 rfl
  let U1 := insert c R
  let U2 := insert c ((U.erase c).filter (fun u => u ∉ R))
  have hRU : R ⊆ U.erase c := fun u hu => ((hmemR u).mp hu).1
  have hmem1 : ∀ u, u ∈ U1 ↔ u = c ∨ u ∈ R := by intro u; simp [U1]
  have hmem2 : ∀ u, u ∈ U2 ↔ u = c ∨ (u ∈ U.erase c ∧ u ∉ R) := by intro u; simp [U2]
  -- closure of `R` under edges avoiding `c`
  have hclosed : ∀ u ∈ R, ∀ v ∈ U.erase c, G.Adj u v → v ∈ R := by
    intro u hu v hv huv
    obtain ⟨-, q, hq⟩ := (hmemR u).mp hu
    exact (hmemR v).mpr ⟨hv, _, hq.append ((IsWalk.single hv).cons huv ((hmemR u).mp hu).1)⟩
  -- walks from the pivot to `c` and from outside `R` to `c`
  have hreachc : ∀ u ∈ U, u ≠ c → ∃ q, IsWalk G U q u c ∧ ∀ v ∈ q.dropLast, v ≠ c := by
    intro u hu huc
    obtain ⟨q, hq⟩ := hconn u hu c hcU
    obtain ⟨q', t, hq', ht, hdl, -⟩ := hq.first_hit (T := {c}) (mem_singleton_self c)
    rw [mem_singleton] at ht
    subst ht
    exact ⟨q', hq', fun v hv h' => hdl v hv (mem_singleton.mpr h')⟩
  have hsub1 : U1 ⊆ U := by
    intro u hu
    rcases (hmem1 u).mp hu with rfl | hu
    · exact hcU
    · exact (mem_erase.mp (hRU hu)).2
  have hsub2 : U2 ⊆ U := by
    intro u hu
    rcases (hmem2 u).mp hu with rfl | hu
    · exact hcU
    · exact (mem_erase.mp hu.1).2
  have hconn1 : ConnIn G U1 := by
    -- every vertex of `U1` is joined to the pivot inside `U1`
    have key : ∀ u ∈ U1, ∃ q, IsWalk G U1 q p0 u := by
      intro u hu
      rcases (hmem1 u).mp hu with rfl | hu
      · obtain ⟨q, hq, hdl⟩ := hreachc p0 (mem_erase.mp hp0).2 (mem_erase.mp hp0).1
        refine ⟨q, hq.1, hq.2.1, hq.2.2.1, fun v hv => ?_⟩
        by_cases hvc : v = u
        · exact (hmem1 v).mpr (Or.inl hvc)
        · have hv' : v ∈ q.dropLast := by
            rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
            by_cases hil : i + 1 = q.length
            · exact absurd (by rw [← hq.getElem_last]; congr 1; omega) hvc
            · exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_dropLast]⟩
          obtain ⟨q', hq'⟩ := hq.reach_of_mem_dropLast hdl hv'
          exact (hmem1 v).mpr (Or.inr ((hmemR v).mpr ⟨hq'.end_mem_set, q', hq'⟩))
      · obtain ⟨-, q, hq⟩ := (hmemR u).mp hu
        refine ⟨q, hq.1, hq.2.1, hq.2.2.1, fun v hv => ?_⟩
        obtain ⟨q', hq'⟩ := hq.reach_of_mem hv
        exact (hmem1 v).mpr (Or.inr ((hmemR v).mpr ⟨hq'.end_mem_set, q', hq'⟩))
    intro u hu v hv
    obtain ⟨q1, h1⟩ := key u hu
    obtain ⟨q2, h2⟩ := key v hv
    exact ⟨_, h1.reverse.append h2⟩
  have hconn2 : ConnIn G U2 := by
    have key : ∀ u ∈ U2, ∃ q, IsWalk G U2 q u c := by
      intro u hu
      rcases (hmem2 u).mp hu with rfl | ⟨hu, huR⟩
      · exact ⟨[u], IsWalk.single ((hmem2 u).mpr (Or.inl rfl))⟩
      · obtain ⟨q, hq, hdl⟩ := hreachc u (mem_erase.mp hu).2 (mem_erase.mp hu).1
        refine ⟨q, hq.1, hq.2.1, hq.2.2.1, fun v hv => ?_⟩
        by_cases hvc : v = c
        · exact (hmem2 v).mpr (Or.inl hvc)
        · have hv' : v ∈ q.dropLast := by
            rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
            by_cases hil : i + 1 = q.length
            · exact absurd (by rw [← hq.getElem_last]; congr 1; omega) hvc
            · exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_dropLast]⟩
          obtain ⟨q', hq'⟩ := hq.reach_of_mem_dropLast hdl hv'
          refine (hmem2 v).mpr (Or.inr ⟨hq'.end_mem_set, fun hvR => huR ?_⟩)
          obtain ⟨-, q'', hq''⟩ := (hmemR v).mp hvR
          exact (hmemR u).mpr ⟨hu, _, hq''.append hq'.reverse⟩
    intro u hu v hv
    obtain ⟨q1, h1⟩ := key u hu
    obtain ⟨q2, h2⟩ := key v hv
    exact ⟨_, h1.append h2.reverse⟩
  have hnotR : ∃ u ∈ U.erase c, u ∉ R := by
    by_contra hall
    push Not at hall
    exact hneq (Subset.antisymm hRU (fun i hi => hall i hi))
  obtain ⟨u2, hu2, hu2R⟩ := hnotR
  have hr1 : c ∈ U1 := mem_insert_self _ _
  obtain ⟨route, hroute, hnd, -⟩ := hconn1.mono_walk hr1 ((hmem1 c).mpr (Or.inl rfl))
  have hcardR : (insert c R).card = R.card + 1 := card_insert_of_notMem hcR
  have hcard2 : U2.card = ((U.erase c).filter (fun u => u ∉ R)).card + 1 :=
    card_insert_of_notMem (by simp)
  have hsplit : ((U.erase c).filter (fun u => u ∈ R)).card +
      ((U.erase c).filter (fun u => u ∉ R)).card = (U.erase c).card :=
    card_filter_add_card_filter_not _
  have hfR : (U.erase c).filter (fun u => u ∈ R) = R := by
    ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hRU h, h⟩⟩
  rw [hfR] at hsplit
  have hUc : (U.erase c).card + 1 = U.card := card_erase_add_one hcU
  have hpos2 : 1 ≤ ((U.erase c).filter (fun u => u ∉ R)).card :=
    card_pos.mpr ⟨u2, mem_filter.mpr ⟨hu2, hu2R⟩⟩
  have hpos1 : 1 ≤ R.card := card_pos.mpr ⟨p0, hp0R⟩
  refine ⟨⟨c, U1, U2, route, (hmem1 c).mpr (Or.inl rfl), (hmem2 c).mpr (Or.inl rfl), hr1,
    hsub1, hsub2, ?_, ?_, ?_, ?_, hconn1, hconn2, ?_, ?_, ?_, hroute, hnd⟩, rfl, rfl, rfl⟩
  · intro u hu
    by_cases huc : u = c
    · exact Or.inl ((hmem1 u).mpr (Or.inl huc))
    by_cases huR : u ∈ R
    · exact Or.inl ((hmem1 u).mpr (Or.inr huR))
    · exact Or.inr ((hmem2 u).mpr (Or.inr ⟨mem_erase.mpr ⟨huc, hu⟩, huR⟩))
  · intro u hu1 hu2'
    rcases (hmem1 u).mp hu1 with h1 | h1
    · exact h1
    rcases (hmem2 u).mp hu2' with h2 | h2
    · exact h2
    · exact absurd h1 h2.2
  · intro x hx y hy hy1 hxy
    by_contra hxc
    have hxR : x ∈ R := ((hmem1 x).mp hx).resolve_left hxc
    have hyc : y ≠ c := fun h => hy1 ((hmem1 y).mpr (Or.inl h))
    exact hy1 ((hmem1 y).mpr (Or.inr (hclosed x hxR y (mem_erase.mpr ⟨hyc, hy⟩) hxy)))
  · intro x hx y hy hy2 hxy
    by_contra hxc
    obtain ⟨hxU, hxR⟩ := ((hmem2 x).mp hx).resolve_left hxc
    have hyc : y ≠ c := fun h => hy2 ((hmem2 y).mpr (Or.inl h))
    have hyR : y ∈ R := by
      by_contra hyR
      exact hy2 ((hmem2 y).mpr (Or.inr ⟨mem_erase.mpr ⟨hyc, hy⟩, hyR⟩))
    exact hxR (hclosed y hyR x hxU hxy.symm)
  · show 2 ≤ (insert c R).card
    omega
  · omega
  · show (insert c R).card + U2.card = U.card + 1
    omega


end Bit.Decision
