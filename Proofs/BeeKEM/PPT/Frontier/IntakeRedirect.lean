module

public import Proofs.BeeKEM.PPT.Frontier.IntakePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select
open Levels (Groups Trials)
open Levels.Meter
open AllowedTargets (combine)
open Flex.Machine (target Target)
open Oracle

variable {P : Suite} {m n q h l l' : Nat}
    (D : Layers.FlexSheet P n m q h l) (E : Layers.FlexSheet P n m q h l')
    (a b : Flex.Machine.Address) (i : Nat) (u : Target (l*(q+1)) h) (v : Target (l'*(q+1)) h)
    (left : target (l*(q+1)) h a = some u) (right : target (l'*(q+1)) h b = some v)
    (branch : u.branch = v.branch) (layer : u.layer = v.layer)
    (place : D.places u.index = E.places v.index)
    (fill : (combine D.cell u.index u.branch).fill = (combine E.cell v.index v.branch).fill)

local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

include left right branch layer place fill

theorem key_redirect (t : Batch.Tape P W (N+1)) (y : OneKey.Meter.Input P)
    (eq : let peer := OneKey.Meter.peer i t y
      ∀ vs keys, (combine D.cell u.index u.branch).observe (Flex.tail peer)
        t.1.1.1.2 (peer 0) vs keys =
        (combine E.cell v.index v.branch).observe (Flex.tail peer) t.1.1.1.2 (peer 0) vs keys) :
    (DerivedCode.request D.places D.device a i t y).value =
      (DerivedCode.request E.places E.device b i t y).value := by
  simp only [DerivedCode.request, OneKey.Meter.assemble_value, DerivedCode.keys, Trials.eval,
    left, right, layer, place, Flex.Machine.hkr_value, Flex.Delivery.nike,
    Flex.Delivery.inspect, Flex.Delivery.rebuild, Flex.Delivery.above, fill]
  split
  · refine congrArg₂ Flex.Machine.answer branch ?_
    split
    · exact eq _ _
    · rfl
  · rw [branch]

theorem enc_redirect (t : Oracle.CipherSample P W N) (w : P.DK × P.Coins) (z : Bool)
    (eq : let s := t.1.1
      ∀ vs keys, (combine D.cell u.index u.branch).observe t.1.2.2 s.1.1.2 s.1.1.1.1.1 vs keys =
        (combine E.cell v.index v.branch).observe t.1.2.2 s.1.1.2 s.1.1.1.1.1 vs keys) :
    encPlay z (DerivedCode.encrypt D.places D.device a i t) w =
      encPlay z (DerivedCode.encrypt E.places E.device b i t) w := by
  simp only [encPlay, DerivedCode.encrypt, Single.Meter.serve_value, DerivedCode.cipher, Trials.eval,
    left, right, layer, place, Wave.Machine.receive, Flex.Machine.messages_value,
    Flex.Machine.cpa_value, Flex.Delivery.se, Flex.Delivery.inspect, Flex.Delivery.rebuild,
    Flex.Delivery.above, fill]
  split
  · refine congrArg₂ Flex.Machine.answer branch ?_
    split
    · exact eq _ _
    · rfl
  · rw [branch]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
