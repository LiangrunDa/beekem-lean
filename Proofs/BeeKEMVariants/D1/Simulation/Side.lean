module

public import Proofs.BeeKEMVariants.D1.Simulation.SideActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

attribute [local instance] Play.Tape.space

variable (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    {f : Feed} {V : Family P bits m r A}

include hs in
theorem dependable (f : Feed) (V : Family P bits m r A)
    (z k : ℕ) (w : ℕ → Bool) (o : Samples S q m r s z) :
    ((game p f s z).run (player V q z) k w o).autoWin = false := by
  rw [run_eq p hs]
  exact D1.dependable _ _ _ _ _ _

theorem transfer_actual (a : Machine.Program)
    (ok : Requirements.Conforms (inputs p hs) (D1Port.family S W m (total r s) a))
    (same : ∀ z k, 1 ≤ k → ∀ u (o : Samples S q m r s z),
      (game p f s z).run (player V q z) k (fun _ ↦ u) o =
        (D1.game (inputs p hs) z).run
          (D1.player (q := q) (D1Port.family S W m (total r s) a) z)
          k (fun _ ↦ u) (repack (r z) (s z) _ _ o)) :
    Secure p s f V := by
  obtain ⟨ε,small,bound⟩ := ok
  refine ⟨ε,small,?_⟩
  intro z k hk
  obtain ⟨ki,adv,_⟩ := bound z k hk
  let g := game p f s z
  let c := D1.game (inputs p hs) z
  let u := player V q z
  let v := D1.player (q := q) (D1Port.family S W m (total r s) a) z
  have eq (b : Bool) (E : Transcript (Fin (m z+1)) → Prop) :
      (law p s z).real {o | E (g.run u k (fun _ ↦ b) o)} =
        (D1.law (inputs p hs) z).real {o | E (c.run v k (fun _ ↦ b) o)} :=
    probability (repack (r z) (s z) (Clock bits q z) (Supply S q m z))
      (g.run u k (fun _ ↦ b)) (c.run v k (fun _ ↦ b)) (same z k hk b) E
  have ind : g.ki (law p s z) u k = c.ki (D1.law (inputs p hs) z) v k :=
    congrArg₂ (fun x y : ℝ ↦ |x-y|) (eq true (Game.Accept k true)) (eq false (Game.Accept k true))
  have chance : g.advantage (law p s z) u k = c.advantage (D1.law (inputs p hs) z) v k :=
    congrArg₂ (fun x y : ℝ ↦ (x+y)/2) (eq true (Game.Wins k true)) (eq false (Game.Wins k false))
  exact ⟨le_trans (le_of_eq (congrArg ENNReal.ofReal ind)) ki,
    le_trans (le_of_eq (congrArg (fun x : ℝ ↦ ENNReal.ofReal (x-1/2)) chance)) adv,
    dependable p hs f V z k⟩

section Abstract

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

include hs in
theorem actual_security (h : HKR S W) (hf : Actual p s f V) (ok : Uniform S W m q r V) :
    Secure p s f V := by
  obtain ⟨a,e⟩ := simulated p hs hf ok
  exact transfer_actual p hs a (D1.security (inputs p hs) _ h
    (D1Port.family_uniform _ _ a p.size.members)) e

end Abstract

open Requirements (Source WordHKR)

include hs in
theorem actual_word (h : WordHKR (fun z ↦ (S.pairs z).length) bits p.program.pair p.program.share)
    (hf : Actual p s f V) (ok : Uniform S W m q r V) : Secure p s f V := by
  obtain ⟨a,e⟩ := simulated p hs hf ok
  exact transfer_actual p hs a (Requirements.word_game (inputs p hs) h
    (D1Port.family_uniform _ _ a p.size.members)) e

include hs in
theorem actual_source {L : ℕ → ℕ} (d : Source L bits) (hm : Source.Fast m)
    (hq : Source.Fast q) (hr : Source.Fast r) (h : WordHKR L bits d.gen d.derive)
    {U : Family d.suite bits m r A} (hf : Actual (d.inputs hm hq hr) s f U)
    (ok : Uniform d.setup d.wire m q r U) :
    Secure (d.inputs hm hq hr) s f U := by
  obtain ⟨a,e⟩ := simulated (d.inputs hm hq hr) hs hf ok
  exact transfer_actual (d.inputs hm hq hr) hs a
    (d.machine hm hq (unary_add' hr hs) h a) e

end BeeKEMVariants.Dynamic.Side
