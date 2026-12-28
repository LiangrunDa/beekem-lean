module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestBoard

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

namespace CountTests

open Phase.Private.Window
open Folded
open OperationTrace (middle)
open Native
open Cuts (Full price)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {F : Boards m q} (pL : PolyBound L) (ph : PolyBound h) (small : Negligible S.honestError)
include room ok

theorem flex_rest (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (cheap : Bounded F L) :
    ActiveSparse S ∧ Transfer.FlexRest hh S (condition pm pq F) := by
  obtain ⟨sparse,pass⟩ := Threshold.checked ok.bits sec
  exact ⟨sparse,fun C ↦ ⟨_,restricted pm pq cheap C.d,
    Threshold.flex_close pm pq pL room ok C sparse (pass C)⟩⟩

theorem flex_close (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (cheap : Bounded F L) (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (failure F)) z (clipped q z k)) := by
  obtain ⟨sparse,rest⟩ := flex_rest (hh := hh) pm pq room ok pL sec cheap
  rw [← excluded pm pq F]
  exact Transfer.flex_close pm pq room sparse ok.bits rest pr fast

include ph small in
theorem flex_all (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (cheap : Bounded F L) (sub : ∀ z k i t, failure F z k i t → u z k i t) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S u r := by
  obtain ⟨sparse,rest⟩ := flex_rest (hh := hh) pm pq room ok pL sec cheap
  exact Transfer.flex_all pm pq room sparse ok.bits ph small rest (includes pm pq sub)

theorem raw_rest (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (cheap : Bounded F L) :
    ActiveSparse S ∧ Transfer.RawRest hh S (condition pm pq F) := by
  obtain ⟨sparse,pass⟩ := Threshold.checked ok.bits sec
  exact ⟨sparse,fun C ↦ ⟨_,restricted pm pq cheap C.d,
    Threshold.raw_close pm pq pL room ok C sparse (pass C) (out C)⟩⟩

theorem raw_close (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (cheap : Bounded F L) (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (failure F)) z (clipped q z k)) := by
  obtain ⟨sparse,rest⟩ := raw_rest (hh := hh) pm pq room ok pL sec out cheap
  rw [← excluded pm pq F]
  exact Transfer.raw_close pm pq room sparse ok.bits rest pr fast

include ph small in
theorem raw_all (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (cheap : Bounded F L) (sub : ∀ z k i t, failure F z k i t → u z k i t) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S u r := by
  obtain ⟨sparse,rest⟩ := raw_rest (hh := hh) pm pq room ok pL sec out cheap
  exact Transfer.raw_all pm pq room sparse ok.bits ph small rest (includes pm pq sub)

end CountTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
