import Endpoint.LinkTransfer
import Endpoint.Pinning

/-! # The actual board left by a fixed exterior

The uniform conditional distribution on an island is the uniform list
coloring law for the induced graph, with the exterior colors deleted.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Link

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V)

noncomputable section

/-- Exterior list of a row of the induced graph. -/
def exteriorList (s : V → C) (i : Y) : Finset C :=
  P \ ((G.neighborFinset i.val) \ Y).image s

theorem exteriorList_mem (s : V → C) (i : Y) (c : C) :
    c ∈ exteriorList G P Y s i ↔
      c ∈ P ∧ ∀ j, G.Adj i.val j → j ∉ Y → s j ≠ c := by
  simp [exteriorList, and_imp]

theorem induced_degree (i : Y) :
    (G.induce (Y : Set V)).degree i + ((G.neighborFinset i.val) \ Y).card =
      G.degree i.val := by
  have hi : (G.induce (Y : Set V)).neighborFinset i =
      (G.neighborFinset i.val).subtype (fun j => j ∈ Y) := by
    ext j
    simp
  have hf : (G.neighborFinset i.val).filter (fun j => j ∈ Y) =
      G.neighborFinset i.val ∩ Y := by ext j; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hi, card_subtype, hf, Nat.add_comm,
    card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]

/-- Each exterior neighbor can remove at most one color. -/
theorem exterior_spare (s : V → C) (hdeg : ∀ i, G.degree i + 2 ≤ P.card) (i : Y) :
    (G.induce (Y : Set V)).degree i + 2 ≤ (exteriorList G P Y s i).card := by
  have hi := induced_degree G Y i
  have hs := hdeg i.val
  let S := ((G.neighborFinset i.val) \ Y).image s
  have h1 : S.card ≤ ((G.neighborFinset i.val) \ Y).card := card_image_le
  have h2 : (S ∩ P).card ≤ S.card := card_le_card inter_subset_left
  unfold exteriorList
  rw [card_sdiff]
  change _ ≤ P.card - (S ∩ P).card
  omega

def paste (s : V → C) (x : Y → C) (i : V) : C :=
  if h : i ∈ Y then x ⟨i,h⟩ else s i

omit [Fintype V] [DecidableEq C] in
@[simp] theorem paste_in (s : V → C) (x : Y → C) (i : Y) :
    paste Y s x i.val = x i := by simp [paste, i.property]

omit [Fintype V] [DecidableEq C] in
theorem paste_out (s : V → C) (x : Y → C) (i : V) (hi : i ∉ Y) :
    paste Y s x i = s i := by simp [paste, hi]

omit [Fintype V] [DecidableEq C] in
theorem paste_injective (s : V → C) : Function.Injective (paste Y s) := by
  intro x y he
  funext i
  simpa only [paste_in] using congrFun he i.val

theorem paste_pinned {s : V → C} (hs : s ∈ Ω G (fun _ => P)) {x : Y → C}
    (hx : x ∈ Ω (G.induce (Y : Set V)) (exteriorList G P Y s)) :
    paste Y s x ∈ pinned G (fun _ => P) Y s := by
  rw [mem_Ω_iff] at hs hx
  refine mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr ⟨?_, ?_⟩, paste_out Y s x⟩
  · intro i
    by_cases hi : i ∈ Y
    · rw [paste, dif_pos hi]
      exact (exteriorList_mem G P Y s ⟨i,hi⟩ _).mp (hx.1 ⟨i,hi⟩) |>.1
    · rw [paste_out _ _ _ _ hi]
      exact hs.1 i
  · intro i j hij
    by_cases hi : i ∈ Y
    · rw [paste, dif_pos hi]
      by_cases hj : j ∈ Y
      · rw [paste, dif_pos hj]
        exact hx.2 ⟨i,hi⟩ ⟨j,hj⟩ hij
      · rw [paste_out _ _ _ _ hj]
        exact ((exteriorList_mem G P Y s ⟨i,hi⟩ _).mp (hx.1 ⟨i,hi⟩) |>.2 j hij hj).symm
    · rw [paste_out _ _ _ _ hi]
      by_cases hj : j ∈ Y
      · rw [paste, dif_pos hj]
        exact (exteriorList_mem G P Y s ⟨j,hj⟩ _).mp (hx.1 ⟨j,hj⟩) |>.2 i hij.symm hi
      · rw [paste_out _ _ _ _ hj]
        exact hs.2 i j hij

/-- Every legal assignment with the selected exterior is represented once. -/
theorem pinned_image {s : V → C} (hs : s ∈ Ω G (fun _ => P)) :
    pinned G (fun _ => P) Y s =
      (Ω (G.induce (Y : Set V)) (exteriorList G P Y s)).image (paste Y s) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha', he⟩ := mem_filter.mp ha
    rw [mem_Ω_iff] at ha'
    refine mem_image.mpr ⟨fun i : Y => a i.val, (mem_Ω_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine (exteriorList_mem G P Y s i _).mpr ⟨ha'.1 i, ?_⟩
      intro j hij hj
      rw [← he j hj]
      exact ha'.2 j i hij.symm
    · intro i j hij
      exact ha'.2 i j hij
    · funext i
      by_cases hi : i ∈ Y
      · simp [paste, hi]
      · exact (paste_out Y s _ i hi).trans (he i hi).symm
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact paste_pinned G P Y hs hx

theorem pinned_mean {s : V → C} (hs : s ∈ Ω G (fun _ => P)) (f : (V → C) → ℝ) :
    finE (pinned G (fun _ => P) Y s) f =
      finE (Ω (G.induce (Y : Set V)) (exteriorList G P Y s)) (fun x => f (paste Y s x)) := by
  rw [pinned_image G P Y hs, finE, finE, sum_image (paste_injective Y s).injOn,
    card_image_of_injOn (paste_injective Y s).injOn]
  rfl

theorem pinned_variance {s : V → C} (hs : s ∈ Ω G (fun _ => P)) (f : (V → C) → ℝ) :
    finVar (pinned G (fun _ => P) Y s) f =
      finVar (Ω (G.induce (Y : Set V)) (exteriorList G P Y s)) (fun x => f (paste Y s x)) := by
  unfold finVar finNormSq finInner
  simp only [pinned_mean G P Y hs]

/-- Availability in a row is unchanged by passing to the induced board. -/
theorem paste_available (s : V → C) (x : Y → C) (i : Y) :
    avail G (fun _ => P) (paste Y s x) i.val =
      avail (G.induce (Y : Set V)) (exteriorList G P Y s) x i := by
  ext c
  rw [avail, avail, mem_filter, mem_filter, exteriorList_mem]
  constructor
  · rintro ⟨hc, hh⟩
    refine ⟨⟨hc, fun j hj hnot => ?_⟩, fun j hj => ?_⟩
    · simpa only [paste_out Y s x j hnot] using hh j hj
    · simpa only [paste_in] using hh j.val hj
  · rintro ⟨⟨hc, hout⟩, hin⟩
    refine ⟨hc, fun j hj => ?_⟩
    by_cases hy : j ∈ Y
    · rw [paste, dif_pos hy]
      exact hin ⟨j,hy⟩ hj
    · rw [paste_out Y s x j hy]
      exact hout j hj hy

theorem paste_palette (s : V → C) (x : Y → C) :
    ∑ i ∈ Y, availCard G (fun _ => P) (paste Y s x) i =
      totalPalette (G.induce (Y : Set V)) (exteriorList G P Y s) x := by
  rw [sum_subtype Y (fun _ => Iff.rfl), totalPalette]
  exact sum_congr rfl fun i _ => congrArg card (paste_available G P Y s x i)

theorem paste_distance (s : V → C) (x y : Y → C) :
    (univ.filter fun i => paste Y s x i ≠ paste Y s y i).card =
      (univ.filter fun i => x i ≠ y i).card := by
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [paste_in] using (mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact Subtype.ext he
  · intro i hi
    have hy : i ∈ Y := by
      by_contra hn
      exact (mem_filter.mp hi).2 (by rw [paste_out Y s x i hn, paste_out Y s y i hn])
    refine ⟨⟨i,hy⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [paste, hy] using (mem_filter.mp hi).2

/-- The actual conditional inequality on the initial graph, before
averaging the colors outside the island. -/
theorem pinned_missing_test (hq : 100 ≤ P.card) (hdeg : ∀ i, G.degree i + 2 ≤ P.card)
    (hsize : 98 * P.card ≤ 100 * Y.card)
    (hupper : 100 * Y.card ≤ 102 * P.card)
    (hD : ∀ v : Y, 100 * (Y.card - 1 - (G.induce (Y : Set V)).degree v) ≤ 2 * P.card)
    {m : (V → C) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hm : ∀ x ∈ Ω G (fun _ => P), 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ a ∈ Ω G (fun _ => P), ∀ b ∈ Ω G (fun _ => P),
      (univ.filter fun i => a i ≠ b i).card ≤ 2 → m a ≤ R * m b)
    (f : (V → C) → ℝ) (s : V → C) (hs : s ∈ Ω G (fun _ => P)) :
    finE (pinned G (fun _ => P) Y s) (fun x =>
      f x ^ 2 * (m x * ((orderedMissing (G.induce (Y : Set V)) : ℝ) / P.card))) ≤
      4*(40 + 4*R) * finE (pinned G (fun _ => P) Y s) (fun x =>
        f x ^ 2 * (m x * (((∑ i ∈ Y, availCard G (fun _ => P) x i : ℕ) : ℝ) / P.card))) +
      (2 + 4*(40 + 4*R)) * (4 * P.card) * finVar (pinned G (fun _ => P) Y s) f := by
  rw [pinned_mean G P Y hs, pinned_mean G P Y hs, pinned_variance G P Y hs]
  simp only [paste_palette G P Y s]
  have hc : Fintype.card ↥(Y : Set V) = Y.card := Fintype.card_coe Y
  refine island_missing_test (G.induce (Y : Set V)) (exteriorList G P Y s) P hq
    (by rw [hc]; exact hsize) (by rw [hc]; exact hupper) (by rw [hc]; exact hD)
    (fun _ => sdiff_subset) (exterior_spare G P Y s hdeg)
    (m := fun x => m (paste Y s x)) hR ?_ ?_ (fun x => f (paste Y s x))
  · exact fun x hx => hm _ (mem_filter.mp (paste_pinned G P Y hs hx)).1
  · intro a ha b hb hd
    apply htilt _ (mem_filter.mp (paste_pinned G P Y hs ha)).1 _
      (mem_filter.mp (paste_pinned G P Y hs hb)).1
    rwa [paste_distance]

theorem average_exterior (f : (V → C) → ℝ) :
    finE (Ω G (fun _ => P)) (fun s => finE (pinned G (fun _ => P) Y s) f) =
      finE (Ω G (fun _ => P)) f := by
  let off : (V → C) → (V → Option C) := fun s i => if i ∈ Y then none else some (s i)
  have hoff (a b : V → C) : off a = off b ↔ ∀ i ∉ Y, a i = b i := by
    constructor
    · intro he i hi
      simpa [off, hi] using congrFun he i
    · intro he
      funext i
      by_cases hi : i ∈ Y
      · simp [off, hi]
      · simp [off, hi, he i hi]
  refine Eq.trans ?_ (finE_given (Ω G (fun _ => P)) off f)
  apply congrArg (finE _)
  funext s
  simp only [given, hoff, pinned]

/-- One island's contribution to the initial squared-test bound, with
the conditional variance in the true exterior. -/
theorem original_missing_test (hq : 100 ≤ P.card) (hdeg : ∀ i, G.degree i + 2 ≤ P.card)
    (hsize : 98 * P.card ≤ 100 * Y.card)
    (hupper : 100 * Y.card ≤ 102 * P.card)
    (hD : ∀ v : Y, 100 * (Y.card - 1 - (G.induce (Y : Set V)).degree v) ≤ 2 * P.card)
    {m : (V → C) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hm : ∀ x ∈ Ω G (fun _ => P), 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ a ∈ Ω G (fun _ => P), ∀ b ∈ Ω G (fun _ => P),
      (univ.filter fun i => a i ≠ b i).card ≤ 2 → m a ≤ R * m b)
    (f : (V → C) → ℝ) :
    finE (Ω G (fun _ => P)) (fun x =>
      f x ^ 2 * (m x * ((orderedMissing (G.induce (Y : Set V)) : ℝ) / P.card))) ≤
      4*(40 + 4*R) * finE (Ω G (fun _ => P)) (fun x =>
        f x ^ 2 * (m x * (((∑ i ∈ Y, availCard G (fun _ => P) x i : ℕ) : ℝ) / P.card))) +
      (2 + 4*(40 + 4*R)) * (4 * P.card) *
        finE (Ω G (fun _ => P)) (fun s => finVar (pinned G (fun _ => P) Y s) f) := by
  have h := finE_mono (Ω G (fun _ => P))
    (pinned_missing_test G P Y hq hdeg hsize hupper hD hR hm htilt f)
  rw [finE_add, finE_smul, finE_smul, average_exterior, average_exterior] at h
  exact h

end

end Endpoint.Link
