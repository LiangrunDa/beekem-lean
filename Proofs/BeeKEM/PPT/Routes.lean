module

public import Proofs.BeeKEM.PPT.Covered
public import Proofs.BeeKEM.PPT.MirrorExample
public import Proofs.BeeKEM.PPT.Checkpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm pq ph room small

theorem mirror_flex (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (exec : FlexGaps S q (listedFlex (mirrorBook m q d) S (fun _ ↦ T))) :
    FlexSecure hh S T :=
  book_flex pm pq ph room small _ (mirror_poly pm pq d) exec
    (uniform_of_zero (mirror_zero r logs))

theorem mirror_raw (d : Nat)
    (logs : Tested (q := q) d (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (exec : RawGaps S q (listedRaw (mirrorBook m q d) S (fun _ ↦ A))) :
    RawSecure hh S A q :=
  book_raw pm pq ph room small _ (mirror_poly pm pq d) exec
    (uniform_of_zero (mirror_zero r logs))

theorem checkpoint_flex
    (logs : Notified (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun _ ↦ flexPlayer T))
    (exec : FlexGaps S q (listedFlex (checkpointBook m q) S (fun _ ↦ T))) :
    FlexSecure hh S T :=
  book_flex pm pq ph room small _ (checkpoint_poly pq) exec
    (uniform_of_zero (checkpoint_zero r logs))

theorem checkpoint_raw
    (logs : Notified (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun _ j z _ ↦ rawPlayer q A j z))
    (exec : RawGaps S q (listedRaw (checkpointBook m q) S (fun _ ↦ A))) :
    RawSecure hh S A q :=
  book_raw pm pq ph room small _ (checkpoint_poly pq) exec
    (uniform_of_zero (checkpoint_zero r logs))

end Proofs.BeeKEM.Security.PPT
