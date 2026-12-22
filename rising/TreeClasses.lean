import Mathlib

/-!
# Weighted tree functions distinguish the stable classes

The admissible functions at a type are the weights of rooted trees with
the weight of the root omitted. A single vertex realizes the constant one.
Joining roots multiplies functions. We use the annihilator characterization
of membership in the linear span to extract an indicator of a class.
-/

open Finset
noncomputable section
namespace Rising.TreeClasses

variable {X Y : Type*}

structure Family (X : Type*) where
  realizes : (X → ℝ) → Prop
  one : realizes (fun _ => 1)
  mul : ∀ {f g}, realizes f → realizes g → realizes (fun x => f x * g x)

namespace Family

variable (A : Family X)

def same (i j : X) : Prop := ∀ f, A.realizes f → f i = f j

def supported (f : X → ℝ) : Prop :=
  ∀ L : (X → ℝ) →ₗ[ℝ] ℝ, (∀ g, A.realizes g → L g = 0) → L f = 0

theorem basic {f : X → ℝ} (hf : A.realizes f) : A.supported f :=
  fun _ h => h _ hf

def test (L : (X → ℝ) →ₗ[ℝ] ℝ) (g : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (fun x => f x * g x)
  map_add' f h := by
    simp only [Pi.add_apply,add_mul]
    exact map_add L (fun x => f x * g x) (fun x => h x * g x)
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact map_smul L a (fun x => f x*g x)

theorem product {f g : X → ℝ} (hf : A.supported f) (hg : A.supported g) :
    A.supported (fun x => f x*g x) := by
  intro L h
  refine hf (test L g) ?_
  intro t ht
  change L (fun x => t x*g x) = 0
  have e : (fun x => t x*g x) = (fun x => g x*t x) := funext fun x => mul_comm _ _
  rw [e]
  exact hg (test L t) (fun _ hu => h _ (A.mul hu ht))

theorem separate (i j : X) :
    ∃ f : X → ℝ, A.supported f ∧ (∀ k, A.same i k → f k = 1) ∧
      (¬ A.same i j → f j = 0) := by
  by_cases h : A.same i j
  · exact ⟨fun _ => 1,A.basic A.one,fun _ _ => rfl,fun hn => (hn h).elim⟩
  unfold same at h
  push Not at h
  obtain ⟨g,hg,ne⟩ := h
  let f := (g i-g j)⁻¹ • (g-g j • (fun _ : X => (1:ℝ)))
  refine ⟨f,?_,?_,?_⟩
  · intro L q
    simp [f,map_smul,map_sub,q g hg,q _ A.one]
  · intro k hk
    simp only [f,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_one,← hk g hg]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
  · intro _
    simp [f]

theorem restrict (i : X) (s : Finset X) :
    ∃ f : X → ℝ, A.supported f ∧ (∀ k, A.same i k → f k = 1) ∧
      (∀ k ∈ s, ¬ A.same i k → f k = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,A.basic A.one,fun _ _ => rfl,by simp⟩
  | insert j s _ ih =>
    obtain ⟨f,hf,of',zf⟩ := ih
    obtain ⟨g,hg,og,zg⟩ := A.separate i j
    refine ⟨fun x => f x*g x,A.product hf hg,fun k hk => ?_,?_⟩
    · simp only [of' k hk,og k hk,one_mul]
    · intro k hk nk
      rcases mem_insert.mp hk with rfl | h
      · simp only [zg nk,mul_zero]
      · simp only [zf _ h nk,zero_mul]

open scoped Classical in
theorem indicator [Fintype X] (i : X) :
    A.supported (fun k => if A.same i k then 1 else 0) := by
  classical
  obtain ⟨f,hf,h1,h0⟩ := A.restrict i univ
  have he : (fun k => if A.same i k then (1:ℝ) else 0) = f := by
    funext k
    by_cases h : A.same i k
    · rw [if_pos h,h1 k h]
    · rw [if_neg h,h0 k (mem_univ _) h]
  rw [he]
  exact hf

variable [Fintype Y]

def branch (h : Y → ℝ) (P : X → Y → ℝ) (i : X) : (Y → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j, (1-P i j)*h j*f j
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

open scoped Classical in
theorem stable (B : Family Y) (h : Y → ℝ) (P : X → Y → ℝ)
    (pos : ∀ j, 0 < h j) (const : ∀ i j, B.same i j → h i = h j)
    (child : ∀ f, B.realizes f → A.realizes (fun x => branch h P x f))
    {x y : X} (eq : A.same x y) (a : Y) :
    (∑ j, if B.same a j then P x j else 0) =
    (∑ j, if B.same a j then P y j else 0) := by
  classical
  have hzero : ∀ f, B.realizes f → (branch h P x-branch h P y) f = 0 :=
    fun f hf => sub_eq_zero.mpr (eq _ (child f hf))
  have hz := B.indicator a (branch h P x-branch h P y) hzero
  change (∑ j, (1-P x j)*h j*(if B.same a j then 1 else 0)) -
    (∑ j, (1-P y j)*h j*(if B.same a j then 1 else 0)) = 0 at hz
  apply mul_left_cancel₀ (pos a).ne'
  apply sub_eq_zero.mp
  rw [← mul_sub,← sum_sub_distrib,mul_sum]
  rw [← sum_sub_distrib] at hz
  have e := congrArg Neg.neg hz
  rw [← sum_neg_distrib,neg_zero] at e
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) e
  by_cases q : B.same a j
  · simp only [if_pos q,const a j q]
    ring
  · simp [q]

end Family
end Rising.TreeClasses
end
