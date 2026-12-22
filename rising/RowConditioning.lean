import RowPowers

/-!
# Conditional expectation on finite fibers

All states have positive mass. In a posterior distribution X can be the
type of supported states. No alphabet size enters the projection argument.
-/

open Finset Function
noncomputable section
namespace Rising.Rows
variable {X I Y : Type*} [Fintype X] [Fintype I] [DecidableEq Y]

structure Law (μ : X → ℝ) : Prop where
  pos : ∀ x, 0 < μ x
  prob : ∑ x, μ x = 1

def mean (μ f : X → ℝ) := ∑ x, μ x * f x
def part (μ : X → ℝ) (A : X → Y) (x : X) :=
  ∑ y, if A y = A x then μ y else 0
def kernel (μ : X → ℝ) (A : X → Y) (x y : X) :=
  (if A y = A x then μ y else 0) / part μ A x
def cond (μ : X → ℝ) (A : X → Y) (f : X → ℝ) (x : X) :=
  ∑ y, kernel μ A x y * f y
def center (μ f : X → ℝ) (x : X) := f x - mean μ f
def project (μ : X → ℝ) (A : X → Y) (f : X → ℝ) :=
  center μ (cond μ A f)
def variance (μ f : X → ℝ) := dot μ (center μ f) (center μ f)

variable {μ : X → ℝ} {A : X → Y} {x y : X}

theorem Law.part_pos (h : Law μ) (A : X → Y) (x : X) : 0 < part μ A x := by
  refine sum_pos' (fun i _ => ?_) ⟨x,mem_univ _,?_⟩
  · split
    · exact (h.pos _).le
    · exact le_rfl
  · simpa using h.pos x

theorem Law.total (h : Law μ) (A : X → Y) (x : X) : ∑ y, kernel μ A x y = 1 := by
  unfold kernel
  rw [← sum_div]
  exact div_self (h.part_pos A x).ne'

theorem detailed (μ : X → ℝ) (A : X → Y) (x y : X) :
    μ x * kernel μ A x y = μ y * kernel μ A y x := by
  by_cases he : A x = A y
  · simp only [kernel,part,he,if_true]
    ring
  · simp [kernel,he,Ne.symm he]

theorem Law.fixed (h : Law μ) (A : X → Y) (f : X → ℝ)
    (hf : ∀ x y, A x = A y → f x = f y) : cond μ A f = f := by
  ext x
  calc
    _ = ∑ y, kernel μ A x y * f x := by
      refine sum_congr rfl fun y _ => ?_
      by_cases he : A y = A x
      · rw [hf y x he]
      · simp [kernel,he]
    _ = _ := by rw [← sum_mul,h.total,one_mul]

theorem adjoint (μ : X → ℝ) (A : X → Y) (f g : X → ℝ) :
    dot μ f (cond μ A g) = dot μ (cond μ A f) g := by
  unfold dot cond
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linarith only [congrArg (· * (f j*g i)) (detailed μ A i j)]

theorem Law.mean_cond (h : Law μ) (A : X → Y) (f : X → ℝ) :
    mean μ (cond μ A f) = mean μ f := by
  have ha := adjoint μ A (fun _ => 1) f
  rw [h.fixed A (fun _ => 1) (by intros; rfl)] at ha
  simpa only [mean,dot,mul_one] using ha

theorem Law.mean_center (h : Law μ) (f : X → ℝ) : mean μ (center μ f) = 0 := by
  unfold mean center
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.prob,one_mul,mean,sub_self]

theorem same (μ : X → ℝ) (f : X → ℝ) (he : A x = A y) :
    project μ A f x = project μ A f y := by
  simp only [project,center,cond,kernel,part,he]

theorem Law.inner_proj (h : Law μ) (A : X → Y) (f g : X → ℝ) :
    dot μ f (project μ A g) = dot μ (project μ A f) (project μ A g) := by
  have hc := adjoint μ A f (project μ A g)
  rw [h.fixed _ _ (fun _ _ he => same _ _ he)] at hc
  rw [hc]
  change _ = dot μ (center μ (cond μ A f)) (project μ A g)
  have hm : mean μ (project μ A g) = 0 := h.mean_center _
  unfold dot
  simp only [center,mul_sub,sub_mul,sum_sub_distrib]
  have hz : ∑ x, μ x * mean μ (cond μ A f) * project μ A g x = 0 := by
    have t := congrArg (mean μ (cond μ A f) * ·) hm
    unfold mean at t
    rw [mul_sum, mul_zero] at t
    rw [← t]
    exact sum_congr rfl fun i _ => by unfold mean; ring
  rw [hz, sub_zero]

theorem Law.proj_symm (h : Law μ) (A : X → Y) (f g : X → ℝ) :
    dot μ f (project μ A g) = dot μ (project μ A f) g := by
  rw [h.inner_proj A f g,dot_symm μ (project μ A f) g,h.inner_proj A g f,dot_symm]

theorem Law.center_cond (h : Law μ) (A : X → Y) (f : X → ℝ) :
    cond μ A (center μ f) = project μ A f := by
  ext x
  change (∑ y, kernel μ A x y * (f y - mean μ f)) =
    (∑ y, kernel μ A x y * f y) - mean μ (cond μ A f)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.total,one_mul,h.mean_cond]

theorem Law.center_once (h : Law μ) (f : X → ℝ) :
    center μ (center μ f) = center μ f := by
  ext i
  exact sub_eq_self.mpr (h.mean_center f)

theorem Law.proj_center (h : Law μ) (A : X → Y) (f : X → ℝ) :
    project μ A (center μ f) = project μ A f := by
  unfold project
  rw [h.center_cond]
  exact h.center_once _

end Rising.Rows
end
