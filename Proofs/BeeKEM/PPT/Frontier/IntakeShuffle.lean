module

public import Proofs.BeeKEM.PPT.Frontier.IntakePrograms
public import Proofs.BeeKEM.PPT.Frontier.IntakeSwapNames

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open Levels.Meter
open Flex.Machine (target)
variable {P : Suite} {n m q h l : Nat} {I : Type}
local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

abbrev Order (m q h : Nat) := Flex.Machine.Address → Wide.Index m q h → Bool

abbrev KeyTape (P : Suite) (n m q h : Nat) :=
  Flex.Machine.Address × Nat ×
    Batch.Tape P (Groups.FlexTape P n m q h) (Wide.count m q h+1)

abbrev EncData (P : Suite) (n m q h : Nat) :=
  (Groups.FlexTape P n m q h × (P.PK × (Wide.Index m q h → Batch.Pair P))) ×
    (Wide.Index m q h → P.DK) × (Wide.Index m q h → P.Coins)

abbrev EncTape (P : Suite) (n m q h : Nat) := Flex.Machine.Address × Nat × EncData P n m q h

def scene (s : W) : Draw P m q h := s.1.1.2.1.1.1

def rename (s : W) (v : Names P m q h) : W :=
  let r := s.1.1.2
  let r' : Plain.Reserve P n m q h := ((((v,r.1.1.1.2),r.1.1.2),r.1.2),r.2)
  (((s.1.1.1,r'),s.1.2),s.2)

def keySwap (M : Order m q h) (t : KeyTape P n m q h) : KeyTape P n m q h :=
  let w := t.2.2
  let p := exchangeAlongSucc (Wide.code m q h) (M t.1) ((scene w.1).1,w.2.1.2)
  (t.1,t.2.1,rename w.1 p.1,(w.2.1.1,p.2),w.2.2)

def encSwap (M : Order m q h) (t : EncTape P n m q h) :
    Flex.Machine.Address × Nat × CipherSample P W N :=
  let w := t.2.2
  let p := exchangeAlong (Wide.code m q h) (M t.1) ((scene w.1.1).1,w.1.2.2)
  (t.1,t.2.1,(rename w.1.1 p.1,(w.1.2.1, Prod.fst ∘ p.2)),w.2)

section
open Phase.Learning.Meter (Generator Primitive)
open RandomBits
variable {P : Nat → Suite} (T : Primitive P) (bits m q h Q : Nat → Nat)

def rawKey (z : Nat) : Generator (KeyTape (P z) (bits z) (m z) (q z) (h z)) :=
  RandomBits.keySamples T (RandomBits.tagged T bits m q h) Q h (fun u ↦ sizes m q h u + 1) z

def rawEnc (z : Nat) : Generator (EncTape (P z) (bits z) (m z) (q z) (h z)) :=
  let n := sizes m q h z
  let first := (T.pairs z).first
  let keys := (T.keys z).vector n
  let coins := (T.coins z).vector n
  let part := first.both ((T.pairs z).vector n)
  let tape := ((RandomBits.tagged T bits m q h z).both part).both (keys.both coins)
  (RandomBits.address (Q z) (h z)).both ((RandomBits.position n).both tape)

end

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
