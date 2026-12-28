module

public import Proofs.BeeKEM.PPT.Frontier.IntakePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select
open Levels (Groups Trials)
open Levels.Meter
open AllowedTargets (combine)
open Oracle

variable {P : Suite} {m n q h l : Nat}

local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

theorem key_silent (D : Layers.FlexSheet P n m q h l) (a : Flex.Machine.Address)
    (i : Nat) (t : Batch.Tape P W (N+1)) (w : (Batch.Pair P × Batch.Pair P) × P.DK)
    (off : ∀ u, Flex.Machine.target (l*(q+1)) h a = some u →
      let peer := OneKey.Meter.peer i t (OneKey.Meter.challenge (P := P) true w)
      ∀ vs keys, (combine D.cell u.index u.branch).observe (Flex.tail peer)
        t.1.1.1.2 (peer 0) vs keys = false) :
    keyPlay true (DerivedCode.request D.places D.device a i t) w =
      keyPlay false (DerivedCode.request D.places D.device a i t) w := by
  have idle (b : Bool) :
      keyPlay b (DerivedCode.request D.places D.device a i t) w =
        Trials.eval l (q+1) h a (fun _ _ _ ↦ false) := by
    rw [keyPlay, DerivedCode.request, OneKey.Meter.assemble_value]
    split
    · simp only [DerivedCode.keys, Trials.eval]
      cases hu : Flex.Machine.target (l*(q+1)) h a with
      | none => rfl
      | some u =>
        let y := OneKey.Meter.challenge (P := P) b w
        have quiet :
            (Flex.Machine.hkrFinish (D.device u.index u.branch) u.layer
              (localize (D.places u.index) t.1).value ⟨y.focus,OneKey.Meter.peer i t y⟩
              t.2.2.2 (OneKey.Meter.key i t y)).value = false := by
          rw [Flex.Machine.hkr_value]
          exact off u hu _ _
        dsimp only
        rw [quiet, ite_self]
    · rfl
  exact (idle true).trans (idle false).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
