import Proofs.BinaryInput

/-! Transfer a list estimator to an ordinary coloring problem.
The zero test uses a fixed accuracy. A large palette needs no random bits. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Binary
open BitLib Est

abbrev Instance := {g : PaletteInput // degMax g.graph ≤ g.q}
abbrev Request := Instance × ℚ × ℚ × Word

def unary (η : ℚ) : Word := Word.unary ⌈1 / η⌉₊

def data (g : CountInput) (η δ : ℚ) : CData × Word := ((parseCount g, η, δ), unary η)

def Accurate (z η δ : ℚ) (b : ℕ) (f : Word → ℚ) : Prop :=
  (∀ t : Bit.Tape b, 0 ≤ f (raw (List.ofFn t)) ∧
    (f (raw (List.ofFn t)) = 0 ↔ z = 0)) ∧
  1 - (δ : ℝ) ≤ Bit.chance (fun t : Bit.Tape b => |f (raw (List.ofFn t)) - z| ≤ η * z)

private theorem always (g : PaletteInput) (η δ : ℚ) (hη : unitError η) (hδ : unitError δ)
    (h : big g η) :
    Accurate (ordinary.Z g) η δ 0 (fun _ => (g.q : ℚ)^g.n) := by
  obtain ⟨hz, he⟩ := large g hη h
  have hp := pow_pos (q_pos hη h) g.n
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ.1
  refine ⟨fun _ => ⟨hp.le, by simp [hp.ne', hz.ne']⟩, ?_⟩
  simpa [Bit.chance, he, Bit.Tape, Fintype.card_fun] using (sub_le_self (1 : ℝ) hd.le)

private theorem transfer_zero (test : CData → Bool) (ht : PT test)
    (hs : ∀ g : CountInput, g.valid → (test (parseCount g, 1/2, 1/2) = true ↔ g.Z = 0)) :
    zeroTest ordinary (fun g => degMax g.graph ≤ g.q) := by
  let a : Instance → Args := fun g => (g.1, unary (1/2))
  have ha : PT a := (PT.subtype_val PT.id).prodMk (PT.const _)
  have hc : PT (fun g : Instance => ((parseCount (expand (a g)), 1/2, 1/2) : CData)) :=
    (parse_pt.comp ha).prodMk (PT.const _)
  have hb : PT (fun g : Instance => decide (big g.1 (1/2))) :=
    big_pt (PT.subtype_val PT.id) (PT.const _)
  have ht' := PT.ite hb (PT.const false) (ht.comp hc)
  refine zeroTest_of_pt (P := ordinary) (ok := fun g => degMax g.graph ≤ g.q)
    (fun _ => rfl) ht' ?_
  intro g
  have hη : unitError (1/2) := by norm_num [unitError]
  by_cases h : big g.1 (1/2)
  · have hz := (large g.1 hη h).1
    rw [if_pos h]
    simp [hz.ne']
  · have eq : expand (a g) = full g.1 := expand_eq _ hη h
    rw [if_neg h, eq, hs _ (valid g.1 g.2), full_Z]

private def args (p : Request) : Args := (p.1.1, p.2.2.2)
private def prepare (p : Request) : CData × Word :=
  ((parseCount (expand (args p)), p.2.1, p.2.2.1), p.2.2.2)

private theorem args_pt : PT args :=
  (PT.subtype_val (PT.fst PT.id)).prodMk (PT.snd (PT.snd (PT.snd PT.id)))

private theorem prepare_pt : PT prepare :=
  ((parse_pt.comp args_pt).prodMk
    ((PT.fst (PT.snd PT.id)).prodMk (PT.fst (PT.snd (PT.snd PT.id))))).prodMk
    (PT.snd (PT.snd (PT.snd PT.id)))

/-- Both branches use a single program. The truncation in `expand` also bounds
the preprocessing cost on inputs for which the output ignores the lists. -/
theorem transfer (test : CData → Bool) (ht : PT test)
    (hs : ∀ g : CountInput, g.valid → (test (parseCount g, 1/2, 1/2) = true ↔ g.Z = 0))
    (coins : CData × Word → Word) (hcoins : PT coins)
    (out : (CData × Word) × Word → ℚ) (hout : PT out)
    (hacc : ∀ g : CountInput, g.valid → ∀ η δ : ℚ, unitError η → unitError δ →
      Accurate g.Z η δ (coins (data g η δ)).len (fun w => out (data g η δ, w))) :
    BinaryCount := by
  refine ⟨transfer_zero test ht hs, ?_⟩
  let count : Request → Word := fun p =>
    if big p.1.1 p.2.1 then Word.nil else coins (prepare p)
  let value : Request × Word → ℚ := fun p =>
    if big p.1.1.1 p.1.2.1 then (p.1.1.1.q : ℚ)^p.1.1.1.n else out (prepare p.1, p.2)
  have hb : PT (fun a : Request => decide (big a.1.1 a.2.1)) :=
    big_pt (PT.subtype_val (PT.fst PT.id)) (PT.fst (PT.snd PT.id))
  have hc : PT count :=
    PT.ite hb (PT.const Word.nil) (hcoins.comp prepare_pt)
  have hv : PT value := by
    have h1 : PT (fun p : Request × Word => p.1) := PT.fst PT.id
    exact PT.ite (hb.comp h1)
      (power_pt.comp (PT.subtype_val (PT.fst h1)))
      (hout.comp ((prepare_pt.comp h1).prodMk (PT.snd PT.id)))
  refine randomizedCount_of_pt (P := ordinary) (ok := fun g => degMax g.graph ≤ g.q)
    (exactZeros := true) (coinLimit := fun _ _ _ _ => True) (fun _ => rfl) hc hv ?_
  intro g η δ hη hδ
  let a : Request := (g, η, δ, unary η)
  refine ⟨trivial, ?_⟩
  simp only [true_implies]
  change Accurate (ordinary.Z g.1) η δ (count a).len (fun w => value (a, w))
  by_cases h : big g.1 η
  · simp only [count, value, a, if_pos h, Word.len_nil]
    exact always g.1 η δ hη hδ h
  · have eq : prepare a = data (full g.1) η δ := by
      have eq' : expand (args a) = full g.1 := expand_eq _ hη h
      unfold prepare
      rw [eq']
      rfl
    have hn : ¬ big a.1.1 a.2.1 := h
    simp only [count, value, if_neg hn, eq]
    rw [← full_Z g.1]
    exact hacc _ (valid g.1 g.2) η δ hη hδ

end Forest.Binary
