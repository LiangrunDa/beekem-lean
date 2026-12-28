module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCausalGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Registration

namespace Rules

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {p : PublicEvent m} {a : Nat}

section
variable (T : FlexCase P bits m q)

theorem flex_accurate (few : AccurateOn bits a (flexMass hh S T p)) :
    Accuracy a (magnitude fun z k ↦ flexEvent hh S T p z (clipped q z k)) := by
  apply Accuracy.mono few
  intro z k _
  by_cases zero : bits z = 0
  · simp only [magnitude,flexEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    (p z (clipped q z k))

end

section
variable (A : RawCase P bits m q)

theorem raw_accurate (few : AccurateOn bits a (rawMass hh S A p)) :
    Accuracy a (magnitude fun z k ↦ rawEvent hh S A p z (clipped q z k)) := by
  apply Accuracy.mono few
  intro z k _
  by_cases zero : bits z = 0
  · simp only [magnitude,rawEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (p z (clipped q z k))

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
