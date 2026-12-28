module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticPrice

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pL : PolyBound L) (ph : PolyBound h) (small : Negligible S.honestError)

theorem includes : Transfer.Includes (prices pm pq L) (CountTests.residual m q L) := by
  intro z k _ _ t _ no
  rw [event_eq] at no
  exact no

include room ok

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

include pL in
theorem flex_prices : Transfer.FlexPass hh S (prices pm pq L) :=
  (flex_pass pm pq room ok sec (paired pm pq pL)).under pm pq ok.bits (inclusion pm pq pL)

include pL in
theorem flex_difference (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (CountTests.residual m q L)) z
        (clipped q z k)) := by
  rw [← event_eq pm pq]
  exact Transfer.flex_transfer pm pq pr ok.bits _ (flex_prices pm pq room ok pL sec) fast

include pL ph small in
theorem flex_all :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (CountTests.residual m q L) r :=
  (flex_prices pm pq room ok pL sec).all pm pq room ok.bits ph small (includes pm pq)

include ph small in
theorem flex_short (few : PolyBound (CountTests.limit q)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (CountTests.denied m q) r := by
  rw [← CountTests.short_eq]
  exact flex_all pm pq room ok few ph small sec

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

include pL in
theorem raw_prices : Transfer.RawPass hh S (prices pm pq L) :=
  (raw_pass pm pq room ok sec out (paired pm pq pL)).under pm pq ok.bits (inclusion pm pq pL)

include pL in
theorem raw_difference (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (CountTests.residual m q L)) z
        (clipped q z k)) := by
  rw [← event_eq pm pq]
  exact Transfer.raw_transfer pm pq pr ok.bits _ (raw_prices pm pq room ok pL sec out) fast

include pL ph small in
theorem raw_all :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (CountTests.residual m q L) r :=
  (raw_prices pm pq room ok pL sec out).all pm pq room ok.bits ph small (includes pm pq)

include ph small in
theorem raw_short (few : PolyBound (CountTests.limit q)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (CountTests.denied m q) r := by
  rw [← CountTests.short_eq]
  exact raw_all pm pq room ok few ph small sec out

end

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
