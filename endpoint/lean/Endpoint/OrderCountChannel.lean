import Endpoint.OrderCountPair
import Endpoint.OrderProjection

/-! # The coloring observation channel in the order average -/

open ColoringFiveQuarters Finset

namespace Endpoint.Order

noncomputable section

variable {S V C X Y : Type*} [DecidableEq S] [Fintype V] [DecidableEq V] [DecidableEq C]
    [Fintype X] [Fintype Y] {t : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (j : S ↪ V) (A : Branches S Y X t)

/-- Observation probabilities conditional on the tuple and original
colouring. The output consists of recorded reports and the surviving
assignment. -/
structure Channel where
  k : (Fin (t+1) ↪ S) → (V → C) → ((Fin (t+1) → Y) × X) → ℝ
  nonneg : ∀ u y, y ∈ Ω G L → ∀ z, 0 ≤ k u y z
  total : ∀ u y, y ∈ Ω G L → ∑ z, k u y z = 1
  joint : ∀ u r x, finE (Ω G L) (fun y => k u y (r,x)) =
    A.mass (u,r) * (A.law (u,r)).prob x
  read : History S Y (t+1) → X → V → C
  read_ext : ∀ u y, y ∈ Ω G L → ∀ z, k u y z ≠ 0 →
    ∀ v ∉ (selected u).image j, read (u,z.1) z.2 v = y v
  read_same : ∀ r (p : A.Mark) x, ∀ v ∉ (selected p.val.1).image j,
    read (reorder r p.val) x v = read p.val x v

namespace Channel

variable {G L j A} (B : Channel G L j A) (f : (V → C) → ℝ)

def F (p : History S Y (t+1)) (x : X) : ℝ :=
  posterior G L (B.k p.1) f (p.2,x)

def D (p : History S Y (t+1)) (x : X) : ℝ :=
  project G L ((selected p.1).image j) f (B.read p x)

lemma common (r : Fin (t+1)) (p : A.Mark) : B.D f (reorder r p.val) = B.D f p.val := by
  funext x
  unfold D
  rw [selected_reorder]
  exact project_eq G L _ f (B.read_same r p x)

lemma integrate (u : Fin (t+1) ↪ S) (g : (Fin (t+1) → Y) × X → ℝ) :
    finE (Ω G L) (fun y => ∑ z, B.k u y z * g z) =
      ∑ r, A.mass (u,r) * (A.law (u,r)).mean (fun x => g (r,x)) := by
  have h (z : (Fin (t+1) → Y) × X) :
      finE (Ω G L) (fun y => B.k u y z * g z) =
        finE (Ω G L) (fun y => B.k u y z) * g z := by
    unfold finE
    rw [← sum_mul, div_mul_eq_mul_div]
  calc
    _ = ∑ z, finE (Ω G L) (fun y => B.k u y z * g z) := by
      unfold finE
      rw [sum_comm, sum_div]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [h, B.joint, Insertion.Law.mean, mul_sum, mul_assoc]

lemma distance (u : Fin (t+1) ↪ S)
    (bad : (V → C) → Prop) [DecidablePred bad] {a b : ℝ}
    (hD : ∀ i : ↥((selected u).image j),
      ((inside G ((selected u).image j)).degree i : ℝ) ≤ a)
    (hb : 2 ≤ b) (hab : 2 * a ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i ∈ (selected u).image j,
      (availCard G L y i : ℝ) < a + b → bad y) :
    ∑ r, A.mass (u,r) * (A.law (u,r)).second
        (fun x => B.F f (u,r) x - B.D f (u,r) x) ≤
      2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f) := by
  have h := observed_projection G L _ (B.k u) f bad hD hb hab hbad
    (B.nonneg u) (B.total u) (fun z => B.read (u,z.1) z.2) (B.read_ext u)
  have hn : 0 ≤ finE (Ω G L) (fun y =>
      ∑ z, B.k u y z * (f y - posterior G L (B.k u) f z) ^ 2) :=
    finE_nonneg _ fun y hy => sum_nonneg fun z _ => mul_nonneg (B.nonneg u y hy z) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_left hn).trans h)
  exact (B.integrate u (fun z => (B.F f (u,z.1) z.2 - B.D f (u,z.1) z.2) ^ 2)).symm

open Insertion

variable [Fintype S] [DecidablePred A.marked]

theorem covariance {U T : Type*} (ht : t < Fintype.card S)
    (P : Forest (History S Y (t+1)) X U T t) (H : A.Mark → X → ℝ)
    (bad : (V → C) → Prop) [DecidablePred bad] {a b : ℝ}
    (hcap : ∀ p, A.marked p → ∀ v,
      ((G.neighborFinset v ∩ (selected p.1).image j).card : ℝ) ≤ a)
    (hb : 2 ≤ b) (hab : 2 * a ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i, i ∈ Set.range j →
      (availCard G L y i : ℝ) < a + b → bad y)
    (hp : P.Preserves (A.pairing ht)) (hs : P.LocalScore (A.pairing ht) H)
    (hc : P.Curvature (A.pairing ht)) :
    |(A.pairing ht).bracket (B.F f) H (Fin.last t)| ≤
      √(((Fintype.card S : ℝ) - t) * (A.pairing ht).Vnext (B.F f) /
        (2 * (t + 1 : ℝ)) * P.L (A.pairing ht) H) +
      √(4 * ((Fintype.card S : ℝ) - t) *
        (2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f)) *
        (A.pairing ht).Q H) := by
  classical
  let good := fun s : Finset S => ∀ v, ((G.neighborFinset v ∩ s.image j).card : ℝ) ≤ a
  refine A.average good (B.F f) (B.D f) ht P H ?_ hcap (B.common f) ?_ hp hs hc
  · have h1 : 0 ≤ finInner (Ω G L) f (Lop G L f) := by
      rw [finInner_Lop_eq_sum_normSq]
      exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
    exact add_nonneg (mul_nonneg (by norm_num) h1)
      (finE_nonneg _ fun y _ => exception_nonneg bad f y)
  · intro u hu
    refine B.distance f u bad ?_ hb hab ?_
    · intro i
      rw [degree_inside]
      exact hu i
    · intro y hy i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact hbad y hy (j v) ⟨v,rfl⟩

end Channel
end
end Endpoint.Order
