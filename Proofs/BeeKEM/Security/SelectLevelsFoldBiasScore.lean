module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBiasTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)

theorem flex_split (T : Tagged P bits m q σ r) (L : Nat → Nat) (z k : Nat) :
    Many.flexGap hh S T (Many.someSlot (CountTests.residual m q L)) z k =
      Many.flexGap hh S T (conflict m q) z k + Many.flexGap hh S T (excess m q L) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.flexGap
  simp only [separate m q L z k,Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
    _ _ (fun t no yes ↦ apart m q L z k t yes no)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include pm pq room ok pr sec

theorem flex_outside (pL : PolyBound L) (ready : FlexFast T) :
    Residual.Close
      (fun z k ↦ totalFlex hh S T z k - Many.flexGap hh S T (conflict m q) z (clipped q z k))
      (fun z k ↦ Many.flexGap hh S T (excess m q L) z (clipped q z k)) :=
  ByRequest.Share.Wallet.remove
    (ByRequest.Static.flex_difference pm pq room ok pL sec pr ready)
    (fun z k ↦ flex_split T L z (clipped q z k))

end

theorem raw_split (A : Phase.Private.Original P bits m σ r) (L : Nat → Nat) (z k : Nat) :
    Many.rawGap hh S A q (Many.someSlot (CountTests.residual m q L)) z k =
      Many.rawGap hh S A q (conflict m q) z k + Many.rawGap hh S A q (excess m q L) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  unfold Many.rawGap
  simp only [separate m q L z k,Lottery.Retry.mean,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    _ _ (fun t no yes ↦ apart m q L z k t yes no)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include pm pq room ok pr sec out

theorem raw_outside (pL : PolyBound L) (ready : RawFast q A) :
    Residual.Close
      (fun z k ↦ totalRaw m q h hh S A z k - Many.rawGap hh S A q (conflict m q) z (clipped q z k))
      (fun z k ↦ Many.rawGap hh S A q (excess m q L) z (clipped q z k)) :=
  ByRequest.Share.Wallet.remove
    (ByRequest.Static.raw_difference pm pq room ok pL sec out pr ready)
    (fun z k ↦ raw_split A L z (clipped q z k))

end

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
