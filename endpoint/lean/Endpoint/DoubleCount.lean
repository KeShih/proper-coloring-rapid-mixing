import Endpoint.MultiLeafCount
import Endpoint.DoublePull

/-! # One and two extensions at a full-list vertex of degree two -/

open Finset ColoringFiveQuarters Endpoint.Forest

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ} {T : Finset ℕ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "Y" => {i : V // i ≠ v}
local notation "U" => {s // s ∈ Ω (support (delete M v)) (L ∘ Subtype.val)}
local notation "π" => (offCenter (M := M) (L := L) v)

/-- The two endpoints may be the same. -/
def Ends (M : Multi V) (v : V) (x y : {i : V // i ≠ v}) : Prop :=
  ∀ i, M.support.Adj v i ↔ i = x.val ∨ i = y.val

omit [Fintype V] in
theorem TwoNeighbors.ends (hn : M.TwoNeighbors v x y) : M.Ends v x y := hn.adj

omit [Fintype V] in
theorem ParallelNeighbor.ends (hn : M.ParallelNeighbor v x) : M.Ends v x x :=
  fun i => by rw [hn.adj, or_self]

variable (hn : M.Ends v x y) (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)

include hn hv in
theorem Ends.colors (u : U) :
    M.extensionColors L v u = (T.erase (u.val x)).erase (u.val y) := by
  ext a
  rw [mem_extensionColors, hv, mem_erase, mem_erase]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨h y ((hn _).mpr (.inr rfl)), h x ((hn _).mpr (.inl rfl)), ha⟩
  rintro ⟨hy, hx, ha⟩
  refine ⟨ha, fun i hi => ?_⟩
  rcases (hn _).mp hi with e | e
  · rw [show i = x from Subtype.ext e]
    exact hx
  · rw [show i = y from Subtype.ext e]
    exact hy

include hn hv hT hL in
theorem Ends.count (u : U) :
    (fiber π u).card = if u.val x = u.val y then 2 else 1 := by
  have hu (i : Y) : u.val i ∈ T := hL i.val (((mem_Ω_iff ..).mp u.property).1 i)
  rw [M.offCenter_count, hn.colors hv]
  split
  · rename_i he
    rw [he, erase_idem, card_erase_of_mem (hu y), hT]
  · rename_i he
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm he, hu y⟩), card_erase_of_mem (hu x), hT]

include hn hv hT hL in
theorem Ends.surjective : Function.Surjective π := by
  intro u
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (fiber π u).card by rw [hn.count hT hL hv]; split <;> decide)
  exact ⟨s, (mem_filter.mp hs).2⟩

include hn hv hT hL in
/-- The two center labels enumerate all colors other than the common endpoint label. -/
theorem Ends.two (u : U) (he : u.val x = u.val y) :
    ∃ s t : X, s ≠ t ∧ fiber π u = {s,t} ∧ π s = u ∧ π t = u ∧
      s.val v ≠ t.val v ∧ T.erase (u.val x) = {s.val v, t.val v} := by
  obtain ⟨s, t, hst, hf⟩ := card_eq_two.mp ((hn.count hT hL hv u).trans (if_pos he))
  have hs : s ∈ fiber π u := by simp [hf]
  have ht : t ∈ fiber π u := by simp [hf]
  let E := M.offCenterEquiv L v u
  have hne : s.val v ≠ t.val v :=
    fun e => hst (congrArg Subtype.val (E.injective
      (show E ⟨s,hs⟩ = E ⟨t,ht⟩ from Subtype.ext e)))
  refine ⟨s, t, hst, hf, (mem_filter.mp hs).2, (mem_filter.mp ht).2, hne, ?_⟩
  have hcolors : M.extensionColors L v u = T.erase (u.val x) := by
    rw [hn.colors hv, ← he, erase_idem]
  rw [← hcolors]
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset (E ⟨s,hs⟩).property
    (singleton_subset_iff.mpr (E ⟨t,ht⟩).property)) ?_
  rw [← M.offCenter_count, hf, card_pair hst, card_pair hne]

/-- A second problem indexed by precisely the equal-endpoint colorings. -/
structure EqualChild {B A : Type*} (q : A → B) (P : B → Prop) : Prop where
  inj : Function.Injective q
  range : ∀ u, (∃ t, q t = u) ↔ P u

theorem EqualChild.sum {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B]
    {q : A → B} {P : B → Prop} (hq : EqualChild q P)
    (F G : B → ℝ) (K : A → ℝ)
    (hs : ∀ u, ¬ P u → F u = G u)
    (hd : ∀ t, F (q t) = G (q t) + K t) :
    (∑ u, F u) = (∑ u, G u) + ∑ t, K t := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  have hsub : univ.image q ⊆ univ := subset_univ _
  rw [← sum_subset hsub (fun u _ hu => sub_eq_zero.mpr (hs _ fun h =>
    hu (mem_image.mpr (by obtain ⟨t,rfl⟩ := (hq.range _).mpr h; exact ⟨t,mem_univ _,rfl⟩)))),
    sum_image hq.inj.injOn]
  exact sum_congr rfl fun t _ => by rw [hd, add_sub_cancel_left]

theorem contract_child {W : Type*} [Fintype W] [DecidableEq W] {N : Multi W}
    {i j : W} (h : i ≠ j) (hij : ¬ N.support.Adj i j) (J : W → Finset ℕ) :
    EqualChild (contractPull h hij J) (fun s => s.val i = s.val j) :=
  ⟨contractPull_injective h hij J, contractPull_range h hij J⟩

variable {W : Type*} [Fintype W] [DecidableEq W] (N : Multi W)
  (J : W → Finset ℕ) (i : W)

abbrev Pinned := (a : ↥(J i)) × ↥(Ω N.support (Function.update J i {a.val}))

def forgetPin (t : N.Pinned J i) : ↥(Ω N.support J) :=
  pinPull (M := N) i J t.1.property t.2

theorem pin_child : EqualChild (N.forgetPin J i) (fun s => s.val i = s.val i) := by
  constructor
  · rintro ⟨a,s⟩ ⟨b,t⟩ he
    have hv' : s.val = t.val := congrArg Subtype.val he
    have hab : a = b := Subtype.ext (((pin_value (M := N) i J s).symm.trans
      (congrFun hv' i)).trans (pin_value (M := N) i J t))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hv')
  · intro s
    have ha := ((mem_Ω_iff ..).mp s.property).1 i
    exact iff_of_true ⟨⟨⟨s.val i, ha⟩, pinColor (M := N) i J s⟩, rfl⟩ rfl

end Endpoint.Multi
