module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherFull

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

namespace Adaptive.Full

open MeasureTheory Batch.Path Wide.Select.Common Oracle
open Phase.Learning.BatchFit
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit n : Nat → Nat}

def height (m r : Nat → Nat) (z : Nat) := Nat.clog 2 (limit m r z + 2) + 1

theorem tall (m r : Nat → Nat) (z : Nat) : 0 < height m r z := Nat.zero_lt_succ _

theorem height_poly (pm : PolyBound m) (pr : PolyBound r) : PolyBound (height m r) :=
  ((bound pm pr).add (PolyBound.const 2)).clog_two.add (PolyBound.const 1)

variable (S : Sampling.Setup P (fun z ↦ n z+1)) (ok : S.Fast)
    (pm : PolyBound m) (pr : PolyBound r) (pu : PolyBound unit)
    (correct : Negligible S.error)

include ok pm pr pu correct

theorem raw_secure
    (games : RawGames (tall m r) S (directory m) positive (limit m r) unit
      (plain P n m r)) :
    RawSecure (tall m r) S (direct (directory m) (plain P n m r)) (limit m r) :=
  Adaptive.raw_secure (tall m r) S (directory m) positive (fun _ ↦ Nat.lt_succ_self _) ok
    pm (bound pm pr) (height_poly pm pr) (PolyBound.const 0) pu (PolyBound.const 1)
    (PolyBound.const 6) correct (paid P n m r _) games

theorem flex_secure
    (games : FlexGames (tall m r) S (directory m) positive unit (supplied P n m r)) :
    FlexSecure (tall m r) S (Adaptive.tagged (directory m) (supplied P n m r)) :=
  Adaptive.flex_secure (tall m r) S (directory m) positive (fun _ ↦ Nat.lt_succ_self _) ok
    pm (bound pm pr) (height_poly pm pr) (PolyBound.const 0) pu (PolyBound.const 1)
    (PolyBound.const 6) correct (paid P n m r _) games

end Adaptive.Full

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
