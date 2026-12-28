module

public import Proofs.BeeKEM.Security.SelectLevelsFairLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal

namespace Layers

def width (L q : Nat → Nat) (z : Nat) := L z * (q z + 1)

structure FlexSheet (P : Suite) (n m q h L : Nat) where
  site : Fin L → Wide.Slot q → Place m q
  cell : Fin L → Wide.Slot q → Bool →
    Flex.Delivery P (Plain.Reserve P n m q h) n h (Wide.count m q h)
  device : Flex.Machine.Code (combine cell)

namespace FlexSheet
variable {P : Suite} {n m q h L : Nat}
variable (D : FlexSheet P n m q h L)

def places := combine D.site

def keys : Trials L (q+1) h (Batch.HKR P (Groups.FlexTape P n m q h)) :=
  fun r a b l ↦ (source (D.site r a)).hk l ((D.cell r a b).nike l)

def cipher : Trials L (q+1) h (Batch.CPA P (Groups.FlexTape P n m q h)) :=
  fun r a b l ↦ (source (D.site r a)).se l ((D.cell r a b).se l)

end FlexSheet

abbrev FlexSheets (P : Nat → Suite) (bits m q h L : Nat → Nat) :=
  ∀ z, Nat → FlexSheet (P z) (bits z) (m z) (q z) (h z) (L z)

structure RawSheet (P : Suite) (n m q h L : Nat) where
  site : Fin L → Wide.Slot q → Place m q
  cell : Fin L → Wide.Slot q → Bool →
    Raw.Delivery P (Plain.Reserve P n m q h) n h (Wide.count m q h)
  device : Raw.Machine.Code (combine cell)

namespace RawSheet
variable {P : Suite} {n m q h L : Nat}
variable (D : RawSheet P n m q h L)

def places := combine D.site

def keys : Trials L (q+1) h (Batch.HKR P (Groups.RawTape P n m q h)) :=
  fun r a b l ↦ (source (D.site r a)).hk l ((D.cell r a b).nike l)

def cipher : Trials L (q+1) h (Batch.CPA P (Groups.RawTape P n m q h)) :=
  fun r a b l ↦ (source (D.site r a)).se l ((D.cell r a b).se l)

def output : Trials L (q+1) h (Wave.PublicProgram P n (Groups.RootTape P n m q h)) :=
  fun r a b l ↦ (source (D.site r a)).output (D.cell r a b) l

end RawSheet

abbrev RawSheets (P : Nat → Suite) (bits m q h L : Nat → Nat) :=
  ∀ z, Nat → RawSheet (P z) (bits z) (m z) (q z) (h z) (L z)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat}

open Levels.Family (FlexCoins RawCoins RootTests)
open Oracle.RandomBits (Programs)
local notation "N" => sizes m q h
local notation "R" => width L q

section Flex

variable (S : Setup P bits) (D : FlexSheets P bits m q h L)

def flexKeys : Batch.NikePrograms P (FlexCoins P bits m q h) :=
  fun z k ↦ Trials.compile (D z k).keys

def flexCipher : Batch.SePrograms P (FlexCoins P bits m q h) :=
  fun z k ↦ Trials.compile (D z k).cipher

def flexShare : Programs (fun z ↦ Atomic.Key (P z)) :=
  RandomBits.programs (RandomBits.keySamples S.T (RandomBits.tagged S.T bits m q h)
    R h (fun z ↦ N z+1)) fun z k x ↦
      DerivedCode.request (D z k).places (D z k).device x.1 x.2.1 x.2.2

def flexEnc : Programs (fun z ↦ Atomic.Cipher (P z)) :=
  RandomBits.programs (RandomBits.cipherSamples S.T (RandomBits.tagged S.T bits m q h)
    R h N) fun z k x ↦
      DerivedCode.encrypt (D z k).places (D z k).device x.1 x.2.1 x.2.2

end Flex
section Raw

variable (S : Setup P bits) (D : RawSheets P bits m q h L)

def rawKeys : Batch.NikePrograms P (RawCoins P bits m q h) :=
  fun z k ↦ Trials.compile (D z k).keys

def rawCipher : Batch.SePrograms P (RawCoins P bits m q h) :=
  fun z k ↦ Trials.compile (D z k).cipher

def rawOutput : RootTests P bits m q h :=
  fun z k ↦ Trials.compile (D z k).output

def rawShare : Programs (fun z ↦ Atomic.Key (P z)) :=
  RandomBits.programs (RandomBits.keySamples S.T (RandomBits.original S.T bits m q h)
    R h N) fun z k x ↦
      OriginalCode.request (D z k).places (D z k).device x.1 x.2.1 x.2.2

def rawEnc : Programs (fun z ↦ Atomic.Cipher (P z)) :=
  RandomBits.programs (RandomBits.cipherSamples S.T (RandomBits.original S.T bits m q h)
    R h N) fun z k x ↦
      OriginalCode.encrypt (D z k).places (D z k).device x.1 x.2.1 x.2.2

def rawExpose : Programs (fun z ↦ Atomic.Output (P z) (bits z)) :=
  RandomBits.programs (RandomBits.Original.publicSamples S.T bits m q h R)
    fun z k x y b ↦ OriginalCode.output (D z k).places (D z k).device (x.2,y,b) x.1

end Raw

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
