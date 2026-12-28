module

public import Proofs.BeeKEM.Security.VisibleRouteSecurity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Phase.Private.Window
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr

theorem flex_scored (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
    (ready : FlexFast T) (u : Spot.Test m q) (e : PublicEvent m)
    (eq : ∀ z k, EndFilter.scored (u.run z k) k = e z k) :
    UniformSmall (magnitude (Many.flexGap hh S T e)) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := (ByRequest.Static.flex_ki (hh := hh) pm pq room ok sec pr
    (FinalTests.flex_fast pq ready u pos)).schedule w pos
  have value (z : Nat) : totalFlex hh S (FinalTests.tagged u w T) z (w z) =
      Many.flexGap hh S T e z (w z) := by
    unfold totalFlex Phase.Randomize.avg Many.flexGap
    refine congrArg mean (funext fun j ↦ ?_)
    unfold Residual.flexTotal
    dsimp only
    rw [FinalTests.flex_player,EndFilter.flex_rate,eq]
  simpa only [Phase.Private.flex_eq,magnitude,value] using small

theorem raw_scored (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
    (ready : RawFast q A) (u : Spot.Test m q) (e : PublicEvent m)
    (eq : ∀ z k, EndFilter.scored (u.run z k) k = e z k) :
    UniformSmall (magnitude (Many.rawGap hh S A q e)) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := (ByRequest.Static.raw_ki (hh := hh) pm pq room ok sec out pr
    (FinalTests.raw_fast pq ready u pos)).schedule w pos
  have value (z : Nat) : totalRaw m q h hh S (FinalTests.original u w A) z (w z) =
      Many.rawGap hh S A q e z (w z) := by
    unfold totalRaw Phase.Randomize.avg Many.rawGap
    refine congrArg mean (funext fun j ↦ ?_)
    unfold Residual.rawTotal
    dsimp only
    rw [FinalTests.raw_player,EndFilter.raw_rate,eq]
  simpa only [Phase.Private.raw_eq,magnitude,value] using small

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
