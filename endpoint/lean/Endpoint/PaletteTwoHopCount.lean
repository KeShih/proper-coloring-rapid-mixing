import Endpoint.PaletteTwoHopDefs

/-! # Counting two-hop paths from a sparse link -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
/-- Each blocked color uses two vertices, or one vertex and one
contribution from its unique blocker. -/
private lemma blockers (x : V → C) (D : Finset C) (R K : Finset V)
    (hocc : ∀ c ∈ D, ∃ l ∈ R, x l = c)
    (huniq : ∀ c ∈ D, ∀ l ∈ R, x l = c → (∀ i ∈ R, x i = c → i = l) → l ∈ K) :
    2 * D.card ≤ R.card + K.card := by
  have h (c) (hc : c ∈ D) : 2 ≤ (R.filter (fun i => x i = c)).card +
      (K.filter (fun i => x i = c)).card := by
    obtain ⟨l,hl,he⟩ := hocc c hc
    have hm : l ∈ R.filter (fun i => x i = c) := mem_filter.mpr ⟨hl,he⟩
    by_cases hsmall : (R.filter (fun i => x i = c)).card ≤ 1
    · have hk := huniq c hc l hl he
        (fun i hi hie => card_le_one.mp hsmall _ (mem_filter.mpr ⟨hi,hie⟩) _ hm)
      have h₁ := card_pos.mpr (show (R.filter fun i => x i = c).Nonempty from ⟨l,hm⟩)
      have h₂ := card_pos.mpr (show (K.filter fun i => x i = c).Nonempty from
        ⟨l,mem_filter.mpr ⟨hk,he⟩⟩)
      omega
    omega
  have hs (B : Finset V) : (∑ c ∈ D, (B.filter (fun i => x i = c)).card) ≤ B.card := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (t := D ∪ B.image x)
      subset_union_left (fun _ _ _ => Nat.zero_le _))
    have hB : Set.MapsTo x (↑B : Set V) (↑(D ∪ B.image x) : Set C) :=
      fun i hi => mem_union_right _ (mem_image_of_mem x hi)
    exact (card_eq_sum_card_fiberwise hB).symm.le
  have ht := sum_le_sum h
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at ht
  exact ht.trans (Nat.add_le_add (hs R) (hs K))

variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (S : Finset V) (x : V → C) (s w : V)

private lemma blocker_location {c : C} (hc : c ∈ target G P x s w)
    {l : V} (hl : l ∈ G.neighborFinset w) (he : x l = c) : l ∈ Q G s w := by
  apply mem_sdiff.mpr
  refine ⟨hl,fun hn => (mem_sdiff.mp hc).2 ?_⟩
  rcases mem_insert.mp hn with rfl|hs
  · exact mem_union_left _ (mem_union_right _ (by simp [← he]))
  · exact mem_union_right _ (mem_image.mpr ⟨l,mem_inter.mpr ⟨hl,hs⟩,he⟩)

private lemma unique_blockers (hb : b G P x s w ≤ A G P x s) :
    2 * (target G P x s w).card ≤ (Q G s w).card +
      (paths G P S x s w).card + (Q G s w \ S).card + 2 * b G P x s w := by
  let D := target G P x s w \ pal G P x w
  let K := paths G P S x s w ∪ (Q G s w \ S)
  have h : 2 * D.card ≤ (Q G s w).card + K.card := by
    apply blockers x
    · intro c hc
      obtain ⟨ht,hfree⟩ := mem_sdiff.mp hc
      have hn : ¬ ∀ i, G.Adj w i → x i ≠ c :=
        fun h => hfree (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩)
      push Not at hn
      obtain ⟨l,hl,he⟩ := hn
      exact ⟨l,blocker_location G P x s w ht ((G.mem_neighborFinset ..).mpr hl) he,he⟩
    · intro c hc l hl he hu
      have ht := (mem_sdiff.mp hc).1
      by_cases hs : l ∈ S
      · refine mem_union_left _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨hl,hs⟩,hb,he.symm ▸ ht,?_⟩)
        intro i hi hie
        exact hu _ (blocker_location G P x s w ht hi (hie.trans he)) (hie.trans he)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hl,hs⟩)
  have hK : K.card ≤ (paths G P S x s w).card + (Q G s w \ S).card := card_union_le _ _
  have hd : D.card + b G P x s w = (target G P x s w).card :=
    card_sdiff_add_card_inter _ _
  omega

private lemma target_size :
    P.card ≤ (target G P x s w).card + A G P x s + 2 +
      (G.neighborFinset w ∩ G.neighborFinset s).card := by
  let R := pal G P x s ∪ {x w, x s}
  let D := (G.neighborFinset w ∩ G.neighborFinset s).image x
  have hd : D.card ≤ (G.neighborFinset w ∩ G.neighborFinset s).card := card_image_le
  have hr : R.card ≤ A G P x s + 2 := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add le_rfl card_le_two
  have h : (target G P x s w).card + (P ∩ (R ∪ D)).card = P.card :=
    card_sdiff_add_card_inter P (R ∪ D)
  have hl : (P ∩ (R ∪ D)).card ≤ R.card + D.card :=
    (card_le_card inter_subset_right).trans (card_union_le _ _)
  omega

omit [DecidableEq C] in
private lemma Q_size (hd : ∀ i, G.degree i + 2 ≤ P.card) (hw : G.Adj s w) :
    (Q G s w).card + 3 + (G.neighborFinset w ∩ G.neighborFinset s).card ≤ P.card := by
  have hi := card_sdiff_add_card_inter (G.neighborFinset w) (insert s (G.neighborFinset s))
  have hr : G.neighborFinset w ∩ insert s (G.neighborFinset s) =
      insert s (G.neighborFinset w ∩ G.neighborFinset s) := by
    rw [inter_comm,insert_inter_of_mem ((G.mem_neighborFinset ..).mpr hw.symm),inter_comm]
  rw [hr,card_insert_of_notMem (by simp),SimpleGraph.card_neighborFinset_eq_degree] at hi
  unfold Q
  have := hd w
  omega

theorem small_b (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (hw : G.Adj s w) (hb : b G P x s w ≤ A G P x s) :
    (ends G S s w).card ≤ (paths G P S x s w).card + 4 * A G P x s ∧
    P.card ≤ (paths G P S x s w).card + 5 * A G P x s +
      (G.neighborFinset w ∩ G.neighborFinset s).card + outside G S w := by
  have hm := unique_blockers G P S x s w hb
  have ht := target_size G P x s w
  have hQ := Q_size G P s w hd hw
  have ho : (Q G s w \ S).card ≤ outside G S w :=
    card_le_card (sdiff_subset_sdiff sdiff_subset (Subset.refl _))
  have he : (ends G S s w).card + (Q G s w \ S).card = (Q G s w).card :=
    card_inter_add_card_sdiff _ _
  have ha : P.card - G.degree s ≤ A G P x s :=
    availCard_ge_sub_degree G (fun _ => P) x s
  have := hd s
  omega

/-- All available colors except the current color outside the target
are available at the root. -/
theorem avail_le_b (_hx : x ∈ Ω G (fun _ => P)) (hw : G.Adj s w) :
    A G P x w ≤ b G P x s w + A G P x s + 1 := by
  let B := target G P x s w ∩ pal G P x w
  have hi : pal G P x w ⊆ B ∪ pal G P x s ∪ {x w} := by
    intro c hc
    obtain ⟨hP,hn⟩ := mem_filter.mp hc
    by_cases he : c = x w
    · exact mem_union_right _ (mem_singleton.mpr he)
    refine mem_union_left _ ?_
    by_cases hz : c ∈ pal G P x s
    · exact mem_union_right _ hz
    refine mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hP,?_⟩,hc⟩)
    intro h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact hz h
      rcases mem_insert.mp h with h|h
      · exact he h
      exact hn _ hw.symm (mem_singleton.mp h).symm
    obtain ⟨i,hi,hie⟩ := mem_image.mp h
    exact hn _ ((G.mem_neighborFinset ..).mp (mem_inter.mp hi).1) hie
  exact (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_singleton _).le))

theorem F_nonneg : 0 ≤ F G P x s w := by unfold F; positivity

theorem large_b (hx : x ∈ Ω G (fun _ => P)) (hw : G.Adj s w)
    (hb : A G P x s < b G P x s w) : 1 ≤ 2 * F G P x s w := by
  have ha : 0 < (A G P x w : ℝ) := by exact_mod_cast availCard_pos hx w
  rw [F, ← mul_div_assoc, le_div_iff₀ ha, one_mul]
  have := avail_le_b G P x s w hx hw
  exact_mod_cast (show A G P x w ≤ 2 * b G P x s w by omega)

end
end Endpoint.TwoHop
