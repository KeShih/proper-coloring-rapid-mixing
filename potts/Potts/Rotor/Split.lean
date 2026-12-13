import Potts.Rotor.Structure

/-! # Splitting at a cut vertex (recursive form of the block–cut tree)

If `G[U]` is connected and `c` is a cut vertex, `U` splits as `U₁ ∪ U₂`
with `U₁ ∩ U₂ = {c}`, no edges between `U₁ - c` and `U₂ - c`, both pieces
connected and smaller, and the root `r ∈ U₁`.

Walks inside a piece `D ∋ c` see the rest of `U` only through `c`, where
the colors outside `D` never change. Removing those colors from `L c`
(`pieceList`) turns trials in `G[U]` into trials in `G[D]` with the same
outcome and preserves the degree condition.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lists of a piece `D` attached at `c`: at `c`, drop the colors that `x`
shows on neighbours of `c` outside `D`. -/
def pieceList (U D : Finset V) (L : V → Finset C) (x : V → Option C) (c : V) : V → Finset C :=
  Function.update L c ((L c).filter (fun k => ∀ u ∈ nbr G U c, u ∉ D → x u ≠ some k))

/-- A split of `U` at a cut vertex `c`, with a route from the root to `c`. -/
structure CutSplit (U : Finset V) (r : V) where
  c : V
  U1 : Finset V
  U2 : Finset V
  route : List V
  hc1 : c ∈ U1
  hc2 : c ∈ U2
  hr1 : r ∈ U1
  hsub1 : U1 ⊆ U
  hsub2 : U2 ⊆ U
  hcover : ∀ u ∈ U, u ∈ U1 ∨ u ∈ U2
  hinter : ∀ u ∈ U1, u ∈ U2 → u = c
  hsep1 : ∀ a ∈ U1, ∀ b ∈ U, b ∉ U1 → G.Adj a b → a = c
  hsep2 : ∀ a ∈ U2, ∀ b ∈ U, b ∉ U2 → G.Adj a b → a = c
  hconn1 : ConnIn G U1
  hconn2 : ConnIn G U2
  hge1 : 2 ≤ U1.card
  hge2 : 2 ≤ U2.card
  hcard : U1.card + U2.card = U.card + 1
  hroute : IsWalk G U1 route r c
  hroute_nd : route.Nodup

variable {G}

theorem CutSplit.hlt1 {U : Finset V} {r : V} (s : CutSplit G U r) : s.U1.card < U.card := by
  have := s.hcard; have := s.hge2; omega

theorem CutSplit.hlt2 {U : Finset V} {r : V} (s : CutSplit G U r) : s.U2.card < U.card := by
  have := s.hcard; have := s.hge1; omega

/-- A prefix of a walk is a walk. -/
theorem IsWalk.prefix {S : Finset V} {q : List V} {a b : V} (h : IsWalk G S q a b) (i : ℕ)
    (hi : i < q.length) : IsWalk G S (q.take (i + 1)) a q[i] := by
  refine ⟨?_, ?_, h.2.2.1.take _, fun v hv => h.2.2.2 v (List.mem_of_mem_take hv)⟩
  · rw [List.head?_take, if_neg (by omega), h.1]
  · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hi]
    rfl

/-- Every vertex of a walk inside `S` is reachable from its start inside `S`. -/
theorem IsWalk.reach_of_mem {S : Finset V} {q : List V} {a b v : V} (h : IsWalk G S q a b)
    (hv : v ∈ q) : ∃ q', IsWalk G S q' a v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, h.prefix i hi⟩

/-- Vertices before the last vertex of a walk, reachable while avoiding `c`. -/
theorem IsWalk.reach_of_mem_dropLast {S : Finset V} {q : List V} {a b v c : V}
    (h : IsWalk G S q a b) (hc : ∀ u ∈ q.dropLast, u ≠ c) (hv : v ∈ q.dropLast) :
    ∃ q', IsWalk G (S.erase c) q' a v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < q.length := by simp at hi; omega
  have hp := h.prefix i hi'
  refine ⟨q.take (i + 1), hp.1, by rw [hp.2.1, List.getElem_dropLast], hp.2.2.1, ?_⟩
  intro u hu
  refine mem_erase.mpr ⟨?_, hp.2.2.2 u hu⟩
  apply hc
  have : q.take (i + 1) = q.dropLast.take (i + 1) := by
    rw [List.dropLast_eq_take, List.take_take]; congr 1; simp at hi; omega
  rw [this] at hu
  exact List.mem_of_mem_take hu

open Classical in
/-- A connected set with a cut vertex splits. -/
theorem exists_cutSplit {U : Finset V} {r : V} (hconn : ConnIn G U) (hr : r ∈ U)
    (h : ¬ NoCut G U) : Nonempty (CutSplit G U r) := by
  simp only [NoCut, not_forall] at h
  obtain ⟨c, hcU, hnc⟩ := h
  simp only [ConnIn, not_forall] at hnc
  obtain ⟨a, ha, b, hb, hab⟩ := hnc
  push Not at hab
  -- the pivot
  let p0 := if r = c then a else r
  have hp0 : p0 ∈ U.erase c := by
    by_cases hrc : r = c
    · simp only [p0, if_pos hrc]; exact ha
    · simp only [p0, if_neg hrc]; exact mem_erase.mpr ⟨hrc, hr⟩
  let R := (U.erase c).filter (fun u => ∃ q, IsWalk G (U.erase c) q p0 u)
  have hmemR : ∀ u, u ∈ R ↔ u ∈ U.erase c ∧ ∃ q, IsWalk G (U.erase c) q p0 u := by
    intro u; simp [R]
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
    obtain ⟨-, q1, h1⟩ := (hmemR a).mp (hall a ha)
    obtain ⟨-, q2, h2⟩ := (hmemR b).mp (hall b hb)
    exact hab _ (h1.reverse.append h2)
  obtain ⟨u2, hu2, hu2R⟩ := hnotR
  have hr1 : r ∈ U1 := by
    by_cases hrc : r = c
    · exact (hmem1 r).mpr (Or.inl hrc)
    · have : p0 = r := by simp only [p0, if_neg hrc]
      exact (hmem1 r).mpr (Or.inr (this ▸ hp0R))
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
    hsub1, hsub2, ?_, ?_, ?_, ?_, hconn1, hconn2, ?_, ?_, ?_, hroute, hnd⟩⟩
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

variable {U D : Finset V} {L : V → Finset C} {c : V}

theorem fill_piece_iff (hD : D ⊆ U) (hsep : ∀ a ∈ D, ∀ b ∈ U, b ∉ D → G.Adj a b → a = c)
    {x z : V → Option C} (hxz : ∀ u, u ∉ D → z u = x u) {h : V} (hh : h ∈ D) :
    Fill G U L z h ↔ Fill G D (pieceList G U D L x c) z h := by
  by_cases hhc : h = c
  · subst hhc
    simp only [Fill, pieceList, Function.update_self, mem_filter]
    constructor
    · rintro ⟨k, hk, hall⟩
      refine ⟨k, ⟨hk, fun u hu huD => ?_⟩, fun u hu => hall u ?_⟩
      · rw [← hxz u huD]; exact hall u hu
      · rw [mem_nbr] at hu ⊢; exact ⟨hD hu.1, hu.2⟩
    · rintro ⟨k, ⟨hk, hout⟩, hall⟩
      refine ⟨k, hk, fun u hu => ?_⟩
      by_cases huD : u ∈ D
      · exact hall u (mem_nbr.mpr ⟨huD, (mem_nbr.mp hu).2⟩)
      · rw [hxz u huD]; exact hout u hu huD
  · have hn : nbr G U h = nbr G D h := by
      ext u
      simp only [mem_nbr]
      constructor
      · rintro ⟨huU, hhu⟩
        refine ⟨?_, hhu⟩
        by_contra huD
        exact hhc (hsep h hh u huU huD hhu)
      · rintro ⟨huD, hhu⟩; exact ⟨hD huD, hhu⟩
    simp only [Fill, pieceList, Function.update_of_ne hhc, hn]

/-- Trials inside a piece have the same outcome in the piece. -/
theorem fails_piece_iff (hD : D ⊆ U) (hsep : ∀ a ∈ D, ∀ b ∈ U, b ∉ D → G.Adj a b → a = c)
    {x : V → Option C} {w : List V} (hw : ∀ u ∈ w, u ∈ D) :
    Fails G U L x w ↔ Fails G D (pieceList G U D L x c) x w := by
  rw [fails_iff, fails_iff]
  refine forall_congr' fun j => forall_congr' fun hj => not_congr ?_
  apply fill_piece_iff hD hsep
  · intro u hu
    apply shift_apply_of_notMem
    intro hu'
    exact hu (hw u (List.mem_of_mem_take hu'))
  · exact hw _ (List.getElem_mem _)

theorem degList_piece (hD : D ⊆ U) (hsep : ∀ a ∈ D, ∀ b ∈ U, b ∉ D → G.Adj a b → a = c)
    (hd : DegList G U L) (x : V → Option C) : DegList G D (pieceList G U D L x c) := by
  intro v hv
  have hn1 : nbr G D v = (nbr G U v).filter (· ∈ D) := by
    ext u; simp only [mem_nbr, mem_filter]
    exact ⟨fun h => ⟨⟨hD h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  by_cases hvc : v = c
  · subst hvc
    simp only [pieceList, Function.update_self]
    set N := nbr G U v
    set B := (L v).filter (fun k => ∃ u ∈ N, u ∉ D ∧ x u = some k)
    have hsub : L v ⊆ (L v).filter (fun k => ∀ u ∈ N, u ∉ D → x u ≠ some k) ∪ B := by
      intro k hk
      by_cases hall : ∀ u ∈ N, u ∉ D → x u ≠ some k
      · exact mem_union_left _ (mem_filter.mpr ⟨hk, hall⟩)
      · push Not at hall
        exact mem_union_right _ (mem_filter.mpr ⟨hk, hall⟩)
    have hB : B.card ≤ (N.filter (· ∉ D)).card := by
      have h1 : B.image some ⊆ (N.filter (· ∉ D)).image x := by
        intro o ho
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ho
        obtain ⟨-, u, hu, huD, hxu⟩ := mem_filter.mp hk
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huD⟩, hxu⟩
      calc B.card = (B.image some).card := (card_image_of_injective _ (Option.some_injective _)).symm
        _ ≤ ((N.filter (· ∉ D)).image x).card := card_le_card h1
        _ ≤ _ := card_image_le
    have hsplit : (N.filter (· ∈ D)).card + (N.filter (· ∉ D)).card = N.card :=
      card_filter_add_card_filter_not _
    have h1 := card_le_card hsub
    have h2 := card_union_le ((L v).filter (fun k => ∀ u ∈ N, u ∉ D → x u ≠ some k)) B
    have h3 : N.card ≤ (L v).card := hd v (hD hv)
    rw [hn1]
    omega
  · have hn : nbr G D v = nbr G U v := by
      rw [hn1]
      apply filter_true_of_mem
      intro u hu
      by_contra huD
      exact hvc (hsep v hv u (mem_nbr.mp hu).1 huD (mem_nbr.mp hu).2)
    simp only [pieceList, Function.update_of_ne hvc, hn]
    exact hd v (hD hv)

end Potts.Rotor
