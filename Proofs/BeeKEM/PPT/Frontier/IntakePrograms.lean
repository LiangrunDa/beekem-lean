module

public import Proofs.BeeKEM.PPT.Frontier.IntakeTotal
public import Proofs.BeeKEM.PPT.Frontier.IntakeAttach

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

open RandomBits (keySamples cipherSamples programs Program)
open Phase.Learning.Meter (Generator)
open Levels.Meter
open Levels.Family (flexGames)
open Layers (flexKeys flexCipher)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h l s : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {D : Nat → FlexSheets P bits m q h l}
local notation "N" => sizes m q h
local notation "R" => Layers.width l q
local notation "src" => Plain.inputs m q h S.S bits
local notation "ownLaw" => fun z ↦ Flex.own (src z) (bits z) (h z) (N z)
local notation "suite" => flexGames S m q h (Atomic.length P bits)

section
variable {V : Suite}

def keyPlay (b : Bool) (c : Atomic.Key V) (w : (Batch.Pair V × Batch.Pair V) × V.DK) :=
  (c (OneKey.Meter.challenge b w)).value

def encPlay (b : Bool) (c : Atomic.Cipher V) (w : V.DK × V.Coins) :=
  (Single.Meter.serve c (Single.Meter.challenge b w.1 w.2)).value

end

variable {X : Nat → Type} {G : ∀ z, Generator (X z)} {J : Type}

def Shares (s : Nat → Nat) (S : Setup P bits) (D : Nat → FlexSheets P bits m q h l)
    (G : ∀ z, Generator (X z)) (v : ∀ z, Nat → J → X z → Atomic.Key (P z)) [Fintype J] : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Merges
    (RandomBits.keySamples S.T (RandomBits.tagged S.T bits m q h) R h (fun z ↦ N z+1) z) (G z)
    (fun (d : Fin (2 ^ s z)) x ↦
      DerivedCode.request (D d.val z k).places (D d.val z k).device x.1 x.2.1 x.2.2)
    (v z k) keyPlay

def Seals (s : Nat → Nat) (S : Setup P bits) (D : Nat → FlexSheets P bits m q h l)
    (G : ∀ z, Generator (X z)) (v : ∀ z, Nat → J → X z → Atomic.Cipher (P z)) [Fintype J] : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Merges
    (RandomBits.cipherSamples S.T (RandomBits.tagged S.T bits m q h) R h N z) (G z)
    (fun (d : Fin (2 ^ s z)) x ↦
      DerivedCode.encrypt (D d.val z k).places (D d.val z k).device x.1 x.2.1 x.2.2)
    (v z k) encPlay

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
