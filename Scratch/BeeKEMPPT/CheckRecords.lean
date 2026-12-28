module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformRecords

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se ph room err

open Records
open Residual (magnitude)

example (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ i, ∃ d, Accuracy i
      (magnitude (Levels.Family.cut q (Records.loss S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (Edits.covers m q r d)))) :=
  client.edit_iff box hk se ph room err

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A) :
    RawSecure hh S A q ↔ ∀ i, ∃ d, Accuracy i
      (magnitude (Levels.Family.cut q (Records.loss S
        (fun _ ↦ Data.unchanged) (fun z a _ ↦ rawPlayer q A a.val z) (Edits.covers m q r d)))) :=
  client.edit_iff box hk se out ph room err

variable {C : Criteria m q r}

example (client : FlexClient (channel S W m) W T) (F : Catalogue C)
    (yes : Records.Covered S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (fun z a ↦ flexPlayer T a.val z) C) :
    FlexSecure hh S T :=
  client.secure_of_records box hk se ph room err F.print F.correct yes

example (out : Frontier.Root S W) (client : RawClient (channel S W m) q A) (F : Catalogue C)
    (yes : Records.Covered S (fun _ ↦ Data.unchanged) (fun z a _ ↦ rawPlayer q A a.val z) C) :
    RawSecure hh S A q :=
  client.secure_of_records box hk se out ph room err F.print F.correct yes

end BeeKEMUniformRecords
