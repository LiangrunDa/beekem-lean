module

public import Proofs.BeeKEM.PPT.Frontier.IntakePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open AllowedTargets (combine)
open Levels.Meter

variable {P : Suite} {m n q h l : Nat}

local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

theorem enc_silent (D : Layers.FlexSheet P n m q h l) (a : Flex.Machine.Address) (i : Nat)
    (t : Oracle.CipherSample P W N) (w : P.DK × P.Coins)
    (off : ∀ u, Flex.Machine.target (l*(q+1)) h a = some u →
      let s := t.1.1
      ∀ vs keys, (combine D.cell u.index u.branch).observe t.1.2.2 s.1.1.2 s.1.1.1.1.1 vs keys =
        false) :
    encPlay true (DerivedCode.encrypt D.places D.device a i t) w =
      encPlay false (DerivedCode.encrypt D.places D.device a i t) w := by
  simp only [encPlay, DerivedCode.encrypt, Oracle.Single.Meter.serve_value, DerivedCode.cipher]
  cases ha : Flex.Machine.target (l*(q+1)) h a with
  | none => rfl
  | some u =>
    have silent (ct : Fin N → P.CT) :
        (Flex.Machine.cpaFinish (D.device u.index u.branch) u.layer
          (localize (D.places u.index) t.1.1).value (Oracle.Single.publicView t) ct).value =
            false := by
      rw [Flex.Machine.cpaFinish, Flex.Machine.finish_value]
      exact off u ha _ _
    simp only [Wave.Machine.receive, silent]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
