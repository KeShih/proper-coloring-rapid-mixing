import Endpoint.Tree

/-! # Relabeling the colors of an unpinned tree estimate -/

namespace Endpoint.Pinning

open Finset ColoringFiveQuarters

variable {V C D : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq D]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- The tree inequality at the root, where every vertex is unpinned. -/
def RootTreeBound : Prop :=
  ∀ σ ∈ Ω G L, ∀ f : (V → C) → ℝ, finVar (Ω G L) f ≤
    (∑ e ∈ inversions G L univ σ, (f e.1 - f e.2) ^ 2 /
      (∑ i ∈ changed univ e.1 e.2, ((L i).card - (G.degree i : ℝ)))) /
        (2 * (Ω G L).card)

variable (emb : C ↪ D)

omit [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq D] in
private lemma paint_inj : Function.Injective (fun x : V → C => emb ∘ x) :=
  fun _ _ h => funext fun i => emb.injective (congrFun h i)

lemma omega_map :
    Ω G (fun i => (L i).map emb) = (Ω G L).image (fun x => emb ∘ x) := by
  ext y
  rw [mem_image]
  constructor
  · intro hy
    obtain ⟨hl,hg⟩ := (mem_Ω_iff _ _ _).mp hy
    choose x hx he using (fun i => mem_map.mp (hl i))
    exact ⟨x, (mem_Ω_iff _ _ _).mpr ⟨hx, fun i j hij heq =>
      hg i j hij ((he i).symm.trans ((congrArg emb heq).trans (he j)))⟩, funext he⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hl,hg⟩ := (mem_Ω_iff _ _ _).mp hx
    exact (mem_Ω_iff _ _ _).mpr ⟨fun i => mem_map.mpr ⟨_, hl i, rfl⟩,
      fun i j hij h => hg i j hij (emb.injective h)⟩

omit [Fintype V] [DecidableEq V] in
lemma changed_map (s : Finset V) (x y : V → C) :
    changed s (emb ∘ x) (emb ∘ y) = changed s x y := by
  ext i
  simp [changed]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma treeFlip_map (s : Finset V) (x y : V → C) :
    TreeFlip G s (emb ∘ x) (emb ∘ y) ↔ TreeFlip G s x y := by
  unfold TreeFlip
  rw [changed_map]
  simp only [Function.comp_apply, emb.injective.eq_iff]

lemma inversions_map (σ : V → C) :
    inversions G (fun i => (L i).map emb) univ (emb ∘ σ) =
      (inversions G L univ σ).image (fun p => (emb ∘ p.1, emb ∘ p.2)) := by
  ext p
  obtain ⟨x,y⟩ := p
  rw [mem_inversions, mem_image]
  simp only [pinned, mem_filter, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, and_true, omega_map G L emb, mem_image]
  constructor
  · rintro ⟨⟨⟨a,ha,rfl⟩, ⟨b,hb,rfl⟩⟩,h⟩
    refine ⟨(a,b), (mem_inversions).mpr ?_, rfl⟩
    simpa [pinned, ha, hb] using (treeFlip_map G emb univ a b).mp h
  · rintro ⟨⟨a,b⟩,h,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨⟨ha,hb⟩,hab⟩ := mem_inversions.mp h
    exact ⟨⟨⟨a, (mem_filter.mp ha).1, rfl⟩, ⟨b,(mem_filter.mp hb).1,rfl⟩⟩,
      (treeFlip_map G emb univ a b).mpr hab⟩

/-- Pull back the root inequality along an embedding of the palette.
No choice of a default color or of a legal coloring is needed. -/
theorem rootTreeBound_of_map (h : RootTreeBound G (fun i => (L i).map emb)) :
    RootTreeBound G L := by
  intro σ hσ f
  let p := fun x : V → C => emb ∘ x
  have hi : Function.Injective p := paint_inj emb
  let g := Function.extend p f (fun _ => (0 : ℝ))
  have he (x : V → C) : g (emb ∘ x) = f x := hi.extend_apply ..
  have hs : emb ∘ σ ∈ Ω G (fun i => (L i).map emb) := by
    rw [omega_map G L emb]
    exact mem_image_of_mem _ hσ
  have hp : Function.Injective (fun q : (V → C) × (V → C) => (p q.1,p q.2)) := by
    intro a b hab
    exact Prod.ext (hi (congrArg Prod.fst hab)) (hi (congrArg Prod.snd hab))
  have h' := h _ hs g
  rw [omega_map G L emb, inversions_map G L emb σ, sum_image hp.injOn,
    card_image_of_injective _ hi] at h'
  unfold finVar finNormSq finInner finE at h' ⊢
  rw [sum_image hi.injOn, sum_image hi.injOn, card_image_of_injective _ hi] at h'
  simpa only [p, he, changed_map, card_map] using h'

end Endpoint.Pinning

