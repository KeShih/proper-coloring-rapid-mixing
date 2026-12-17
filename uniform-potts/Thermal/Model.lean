import Thermal.Dual
import Potts.Counting.Decompose
import Optimal.SplitPair
import Optimal.Cut

/-! Positive-temperature Potts laws and arbitrary boundary conditions. -/
open Finset Potts
open Optimal (phi)
open Optimal.Split (outside)
open Endpoint.Pinning (liveDeg)
namespace Thermal
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) {B : ℝ}

def law (hB : 0 < B) : Mass (V → ℕ) where
  w x := B ^ (mono G x).card
  pos _ := pow_pos hB _

def space (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :=
  Fintype.piFinset (fun _ : V => range q)

def pin (s : Finset V) (σ : V → ℕ) :=
  (space V q).filter (fun x => ∀ i, i ∉ s → x i = σ i)

def pinList (s : Finset V) (σ : V → ℕ) (i : V) :=
  if i ∈ s then range q else {σ i}

def inside (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ s ∧ j ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (s : Finset V) : DecidableRel (inside G s).Adj :=
  inferInstanceAs (DecidableRel fun i j => G.Adj i j ∧ i ∈ s ∧ j ∈ s)

variable {q G} {s a b : Finset V} {σ x y : V → ℕ} {i : V}

lemma in_space : x ∈ space V q ↔ ∀ i, x i ∈ range q := Fintype.mem_piFinset

lemma pin_ne (hσ : σ ∈ space V q) (s : Finset V) : (pin q s σ).Nonempty :=
  ⟨σ, mem_filter.mpr ⟨hσ,fun _ _ => rfl⟩⟩

lemma pinList_subset (hσ : σ ∈ space V q) (s : Finset V) (i : V) :
    pinList q s σ i ⊆ range q := by
  by_cases h : i ∈ s
  · simp [pinList,h]
  · simpa [pinList,h] using in_space.mp hσ i

lemma pinList_eq (hσ : σ ∈ space V q) (s : Finset V) :
    Fintype.piFinset (pinList q s σ) = pin q s σ := by
  ext x
  rw [Fintype.mem_piFinset,pin,mem_filter,in_space]
  constructor
  · intro hx
    exact ⟨fun i => pinList_subset hσ s i (hx i), fun i hi => by
      simpa [pinList,hi] using hx i⟩
  · rintro ⟨hx,he⟩ i
    by_cases hi : i ∈ s
    · simpa [pinList,hi] using hx i
    · simp [pinList,hi,he i hi]

lemma inside_degree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) :
    (inside G s).degree i = if i ∈ s then liveDeg G s i else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (inside G s).neighborFinset i = if i ∈ s then s.filter (G.Adj i) else ∅ := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    change (G.Adj i j ∧ i ∈ s ∧ j ∈ s) ↔ _
    by_cases hi : i ∈ s <;> simp [hi, and_comm]
  rw [h]
  split <;> rfl

lemma pin_fiber (ha : a ⊆ s) (hx : x ∈ pin q s σ) :
    (pin q s σ).filter (fun y => outside a y = outside a x) = pin q a x := by
  ext y
  simp only [pin,mem_filter]
  constructor
  · rintro ⟨⟨hy,-⟩,h⟩
    exact ⟨hy,fun i hi => congrFun h ⟨i,hi⟩⟩
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun i hi => ?_⟩,funext fun i => h i i.2⟩
    exact (h i (fun hia => hi (ha hia))).trans ((mem_filter.mp hx).2 i hi)

lemma pin_erase (hx : x ∈ pin q s σ) (i : V) :
    (pin q s σ).filter (fun y => y i = x i) = pin q (s.erase i) x := by
  ext y
  simp only [pin,mem_filter]
  constructor
  · rintro ⟨⟨hy,hy'⟩,he⟩
    refine ⟨hy,fun j hj => ?_⟩
    by_cases h : j = i
    · rwa [h]
    · have hj' : j ∉ s := fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩)
      exact (hy' j hj').trans ((mem_filter.mp hx).2 j hj').symm
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun j hj => ?_⟩,h i (notMem_erase _ _)⟩
    exact (h j (fun hjs => hj (mem_of_mem_erase hjs))).trans ((mem_filter.mp hx).2 j hj)

lemma pin_univ (σ : V → ℕ) (q : ℕ) : pin q univ σ = space V q := by simp [pin]

lemma pin_self (hx : x ∈ space V q) : pin q ∅ x = {x} := by
  ext y
  simp only [pin,mem_filter,mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (notMem_empty i), by
    rintro rfl
    exact ⟨hx,fun _ _ => rfl⟩⟩

lemma pin_swap (hy : y ∈ pin q s x) : pin q s y = pin q s x := by
  ext z
  simp only [pin,mem_filter]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [(mem_filter.mp hy).2 i hi]

variable (μ : Mass (V → ℕ)) (q : ℕ)
def P (i : V) (f : (V → ℕ) → ℝ) (x : V → ℕ) := E μ (pin q {i} x) f

def site (T : Finset (V → ℕ)) (i : V) (f : (V → ℕ) → ℝ) :=
  E μ T (fun x => phi (f x) - phi (P μ q i f x))

def PinnedAT (s : Finset V) (σ : V → ℕ) (D : V → ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ pin q s σ, 0 ≤ f x) →
    ent μ (pin q s σ) f ≤ ∑ i ∈ s, D i * site μ q (pin q s σ) i f

def AT (C : ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ space V q, 0 ≤ f x) →
    ent μ (space V q) f ≤ C * ∑ i, site μ q (space V q) i f

variable {q} {f : (V → ℕ) → ℝ}
lemma site_eq (hi : i ∈ s) (σ : V → ℕ) (q : ℕ) (f : (V → ℕ) → ℝ) :
    site μ q (pin q s σ) i f =
      E μ (pin q s σ) (fun x => ent μ (pin q {i} x) f) := by
  let T := pin q s σ
  have he (x) (hx : x ∈ T) : T.filter (fun y => outside {i} y = outside {i} x) = pin q {i} x :=
    pin_fiber (singleton_subset_iff.mpr hi) hx
  have he' : E μ T (given μ T (outside {i}) (fun x => phi (f x))) = E μ T (fun x => phi (f x)) :=
    E_given _ _ _ _
  rw [site, E_sub, ← he', ← E_sub]
  refine E_congr _ _ fun x hx => ?_
  unfold given
  rw [he x hx]
  rfl

lemma site_nonneg (hi : i ∈ s) (hf : ∀ x ∈ pin q s σ, 0 ≤ f x) :
    0 ≤ site μ q (pin q s σ) i f := by
  rw [site_eq μ hi]
  refine E_nonneg _ _ fun x hx => ent_nonneg _ _ fun y hy => ?_
  rw [← pin_fiber (singleton_subset_iff.mpr hi) hx] at hy
  exact hf _ (mem_filter.mp hy).1

end
end Thermal
