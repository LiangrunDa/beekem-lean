module

public import Proofs.BeeKEMVariants.D1.Simulation.SideProbability
public import Proofs.BeeKEMVariants.D1.Simulation.RequirementsReady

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

def Secure (p : Inputs S W m q r) (s : ℕ → ℕ) (f : Feed) (V : Family P bits m r A) : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ z k, 1 ≤ k →
    let g := game p f s z
    let a := player V q z
    ENNReal.ofReal (g.ki (law p s z) a k) ≤ ε z ∧
      ENNReal.ofReal (g.advantage (law p s z) a k - 1/2) ≤ ε z ∧
      ∀ w o, (g.run a k w o).autoWin = false

variable (p : Inputs S W m q r) (hs : ComputableInPolyTime s encUnary encUnary)
    {f : Feed} {V : Family P bits m r A}

theorem transfer
    (ok : Requirements.Conforms (inputs p hs) (composite S W f s V)) :
    Secure p s f V := by
  obtain ⟨ε,small,bound⟩ := ok
  refine ⟨ε,small,?_⟩
  intro z k hk
  obtain ⟨ki,adv,reliable⟩ := bound z k hk
  dsimp only
  refine ⟨?_,?_,fun w o ↦ ?_⟩
  · rw [ki_eq p hs]
    exact ki
  · rw [advantage_eq p hs]
    exact adv
  rw [run_eq p hs]
  exact reliable w _

section Abstract

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

include hs in
theorem security (h : HKR S W) (hf : f.Fast s q) (ok : Uniform S W m q r V) :
    Secure p s f V :=
  transfer p hs (D1.security (inputs p hs) _ h (uniform p.size.privateBits hf ok))

end Abstract

open Requirements (Source WordHKR)

include hs in
theorem word_security
    (h : WordHKR (fun z ↦ (S.pairs z).length) bits p.program.pair p.program.share)
    (hf : f.Fast s q) (ok : Uniform S W m q r V) : Secure p s f V :=
  transfer p hs (Requirements.word_game (inputs p hs) h (uniform p.size.privateBits hf ok))

variable {L : ℕ → ℕ} (d : Source L bits) (hm : Source.Fast m) (hq : Source.Fast q)
    (hr : Source.Fast r)

include hs in
theorem source_security (h : WordHKR L bits d.gen d.derive)
    (hf : f.Fast s q) {U : Family d.suite bits m r A}
    (ok : Uniform d.setup d.wire m q r U) : Secure (d.inputs hm hq hr) s f U :=
  transfer (d.inputs hm hq hr) hs
    (d.game hm hq (unary_add' hr hs) h (uniform hr hf ok))

include hs in
theorem machine_security (h : WordHKR L bits d.gen d.derive)
    (hf : f.Fast s q) (a : Machine.Program) :
    Secure (d.inputs hm hq hr) s f (machine d.setup d.wire m r a) :=
  source_security hs d hm hq hr h hf (machine_uniform _ _ a hm)

end BeeKEMVariants.Dynamic.Side
