import Endpoint.HistoryState
import Endpoint.TreeColors
import Endpoint.Statement

/-! # The finite palette and the original coloring law

Color embeddings preserve the uniform mean and commute with single-site
updates. For the initial reveal frame the embedding is the value map on
the finite palette, whose image is the original set of natural colors.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

variable {V C D : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq D]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (e : C ↪ D)

lemma finE_map_colors (f : (V → D) → ℝ) :
    finE (Ω G L) (fun x => f (e ∘ x)) = finE (Ω G (fun i => (L i).map e)) f := by
  have hinj : Function.Injective (fun x : V → C => e ∘ x) :=
    fun _ _ h => funext fun i => e.injective (congrFun h i)
  rw [omega_map G L e]
  unfold finE
  rw [sum_image hinj.injOn, card_image_of_injective _ hinj]

omit [DecidableEq V] in
lemma avail_map_colors (x : V → C) (i : V) :
    avail G (fun j => (L j).map e) (e ∘ x) i = (avail G L x i).map e := by
  ext a
  simp only [avail, mem_filter, mem_map, Function.comp_apply]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,h⟩
    exact ⟨c, ⟨hc, fun j hj he => h j hj (congrArg e he)⟩, rfl⟩
  · rintro ⟨c,⟨hc,h⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩, fun j hj he => h j hj (e.injective he)⟩

omit [Fintype V] [DecidableEq C] [DecidableEq D] in
lemma recolor_map_colors (x : V → C) (i : V) (c : C) :
    recolor (e ∘ x) i (e c) = e ∘ recolor x i c := by
  funext j
  by_cases h : j = i
  · simp [h, recolor]
  · simp [h, recolor]

lemma Pv_map_colors (f : (V → D) → ℝ) (x : V → C) (i : V) :
    Pv G L i (fun y => f (e ∘ y)) x = Pv G (fun j => (L j).map e) i f (e ∘ x) := by
  unfold Pv availCard
  rw [avail_map_colors, card_map, sum_map]
  simp_rw [recolor_map_colors]

lemma Lop_map_colors (f : (V → D) → ℝ) (x : V → C) :
    Lop G L (fun y => f (e ∘ y)) x = Lop G (fun j => (L j).map e) f (e ∘ x) := by
  unfold Lop Qv
  exact sum_congr rfl fun i _ => congrArg (fun t => f (e ∘ x) - t) (Pv_map_colors G L e f x i)

lemma energy_map_colors (f : (V → D) → ℝ) :
    finInner (Ω G L) (fun y => f (e ∘ y)) (Lop G L (fun y => f (e ∘ y))) =
      finInner (Ω G (fun j => (L j).map e)) f (Lop G (fun j => (L j).map e) f) := by
  unfold finInner
  rw [← finE_map_colors]
  simp_rw [Lop_map_colors]

end Endpoint.Pinning

namespace Endpoint.History.Frame

open Pinning

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (h : ∀ i, G.degree i < Fintype.card (Fin q))
    (f : (V → ℕ) → ℝ)

private def valEmbedding (q : ℕ) : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

omit [Fintype V] [DecidableEq V] in
private lemma mapped_lists :
    (fun _ : V => univ.map (valEmbedding q)) = unifList q := by
  funext i
  ext c
  rw [unifList, mem_range, mem_map]
  exact ⟨by rintro ⟨k,_,rfl⟩; exact k.isLt, fun hc => ⟨⟨c,hc⟩, mem_univ _, rfl⟩⟩

theorem initial_finE :
    finE (initial G h).space (fun x => f (Fin.val ∘ x)) = finE (Ω G (unifList q)) f := by
  have eq := finE_map_colors G (fun _ => univ) (valEmbedding q) f
  rw [mapped_lists] at eq
  exact eq

theorem initial_finNormSq :
    finNormSq (initial G h).space (fun x => f (Fin.val ∘ x)) =
      finNormSq (Ω G (unifList q)) f :=
  initial_finE G h (fun x => f x * f x)

theorem initial_energy :
    finInner (initial G h).space (fun x => f (Fin.val ∘ x))
        (Lop (initial G h).graph (initial G h).palette (fun x => f (Fin.val ∘ x))) =
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have eq := energy_map_colors G (fun _ => univ) (valEmbedding q) f
  rw [mapped_lists] at eq
  exact eq

theorem initial_availCard (x : V → Fin q) (i : V) :
    availCard (initial G h).graph (initial G h).palette x i =
      availCard G (unifList q) (Fin.val ∘ x) i := by
  have eq := avail_map_colors G (fun _ => univ) (valEmbedding q) x i
  rw [mapped_lists] at eq
  unfold availCard
  exact (congrArg card eq |>.trans (card_map _)).symm

end Endpoint.History.Frame
