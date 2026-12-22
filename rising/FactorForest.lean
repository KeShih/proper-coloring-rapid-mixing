import Mathlib

/-!
# Factor tables and forest selection

A port is a single argument of a factor. The ports are partitioned in two
ways, by factor and by site. A site can occur several times in a factor
after contraction of the unit-strength subgraph.
-/

open Finset
namespace Rising.Factors
noncomputable section

structure Data (E V : Type*) where
  site : E → V
  ports : E → Finset E
  a : E → ℝ
  x : E → ℝ
  s : V → ℝ
  k : ℝ

namespace Data

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (D : Data E V)

def near (i : V) := univ.filter fun e => D.site e = i
def rest (e : E) := (D.ports e).erase e
def Y (e : E) := ∑ f ∈ D.rest e, D.x f
def wt (e : E) := D.s (D.site e)
def big (e : E) : Prop := D.Y e < D.a e * D.x e
def kept (e : E) : Prop := ∃ p ∈ D.ports e, D.big p
def ct (e : E) := ((D.rest e).card : ℝ)

structure Valid : Prop where
  k2 : 2 ≤ D.k
  mem : ∀ e, e ∈ D.ports e
  same : ∀ e, ∀ f ∈ D.ports e, D.ports f = D.ports e
  equal : ∀ e, ∀ f ∈ D.ports e, D.a f = D.a e
  size : ∀ e, 1 ≤ D.ct e ∧ D.ct e ≤ D.k - 1
  ap : ∀ e, 0 < D.a e
  alt : ∀ e, D.a e < 1
  xp : ∀ e, 0 < D.x e
  total : ∀ i, D.s i = 1 + ∑ f ∈ D.near i, D.a f * D.Y f
  arrive : ∀ e, D.wt e = D.x e + D.a e * D.Y e

variable {D}

theorem Valid.flip (h : D.Valid) {e f : E} (hm : f ∈ D.ports e) : e ∈ D.ports f := by
  rw [h.same e f hm]
  exact h.mem _

theorem Valid.Y_nonneg (h : D.Valid) (e : E) : 0 ≤ D.Y e :=
  sum_nonneg fun i _ => (h.xp i).le

theorem Valid.wt_pos (h : D.Valid) (e : E) : 0 < D.wt e := by
  rw [h.arrive]
  exact add_pos_of_pos_of_nonneg (h.xp e) <| mul_nonneg (h.ap e).le (h.Y_nonneg e)

theorem Valid.other (h : D.Valid) {e f : E} (hm : f ∈ D.rest e) : D.x f ≤ D.Y e :=
  single_le_sum (fun i _ => (h.xp i).le) hm

theorem Valid.Y_add (h : D.Valid) {e f : E} (hm : f ∈ D.ports e) :
    D.x f + D.Y f = D.x e + D.Y e := by
  unfold Y rest
  rw [add_sum_erase _ _ (h.mem f), add_sum_erase _ _ (h.mem e), h.same e f hm]

theorem Valid.height_order (h : D.Valid) {e f : E} (hm : f ∈ D.ports e) :
    D.wt f ≤ D.wt e ↔ D.x f ≤ D.x e := by
  have he : D.wt e - D.wt f = (1-D.a e)*(D.x e-D.x f) := by
    rw [h.arrive, h.arrive, h.equal e f hm]
    linarith only [congrArg (D.a e * ·) (h.Y_add hm)]
  rw [← sub_nonneg, he, mul_nonneg_iff_of_pos_left (sub_pos.mpr (h.alt e)), sub_nonneg]

theorem Valid.increase (h : D.Valid) {e f : E} (hb : D.big e) (hm : f ∈ D.rest e) :
    D.wt f < D.wt e := by
  have hx : D.x f < D.x e := (h.other hm).trans_lt <|
    hb.trans (mul_lt_of_lt_one_left (h.xp e) (h.alt e))
  exact lt_of_not_ge fun hl =>
    hx.not_ge ((h.height_order (h.flip (mem_erase.mp hm).2)).mp hl)

theorem Valid.one_exit (h : D.Valid) {e f : E} (hef : D.site e = D.site f)
    (he : D.x e < D.a e * D.Y e) (hf : D.x f < D.a f * D.Y f) : e = f := by
  by_contra hn
  have hm : e ∈ D.near (D.site e) := by simp [near]
  have fm : f ∈ (D.near (D.site e)).erase e := mem_erase.mpr ⟨Ne.symm hn, by simp [near, hef]⟩
  have hf' : D.a f * D.Y f ≤ ∑ i ∈ (D.near (D.site e)).erase e, D.a i * D.Y i :=
    single_le_sum (fun i _ => mul_nonneg (h.ap i).le (h.Y_nonneg i)) fm
  have ht := h.total (D.site e)
  rw [← add_sum_erase _ _ hm] at ht
  have hw : D.wt e = D.wt f := by simp only [wt, hef]
  linarith only [hf', he, hf, ht, h.arrive e, h.arrive f, hw, show D.wt e = D.s (D.site e) from rfl]

theorem Valid.points (h : D.Valid) {e f : E} (hb : D.big e) (hm : f ∈ D.rest e) :
    D.x f < D.a f * D.Y f := by
  have he : e ∈ D.rest f :=
    mem_erase.mpr ⟨Ne.symm (mem_erase.mp hm).1, h.flip (mem_erase.mp hm).2⟩
  rw [h.equal e f (mem_erase.mp hm).2]
  exact ((h.other hm).trans_lt hb).trans_le (mul_le_mul_of_nonneg_left (h.other he) (h.ap e).le)

/-- No nonempty retained subgraph can have minimum incidence degree two
on both sides of the bipartition. -/
theorem Valid.forest (h : D.Valid) (C : Finset E)
    (hk : ∀ e ∈ C, D.kept e)
    (hf : ∀ e ∈ C, ∃ q ∈ C, q ∈ D.rest e)
    (hv : ∀ e ∈ C, ∃ p ∈ C, D.site p = D.site e ∧ p ≠ e) : C = ∅ := by
  by_contra he
  obtain ⟨e,hem,hl⟩ := exists_min_image C D.wt (nonempty_iff_ne_empty.mpr he)
  have forces (p : E) (hp : p ∈ C) (hpe : D.site p = D.site e) :
      D.x p < D.a p * D.Y p := by
    obtain ⟨j,hj,hb⟩ := hk p hp
    by_cases hne : p = j
    · subst j
      obtain ⟨q,hq,hqp⟩ := hf p hp
      have hh := h.increase hb hqp
      have hm : D.wt p = D.wt e := by simp only [wt,hpe]
      exact False.elim <| (hl q hq).not_gt (hh.trans_eq hm)
    · exact h.points hb (mem_erase.mpr ⟨hne,h.flip hj⟩)
  obtain ⟨p,hp,hs,hn⟩ := hv e hem
  exact hn <| h.one_exit hs (forces p hp hs) (forces e hem rfl)

end Data
end
end Rising.Factors
