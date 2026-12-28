module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionReports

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

variable {E : Condition m q} {u v : Many.Test m q}

theorem reports_include (pq : PolyBound q) (x : Reports D u) (y : Reports E v) :
    Includes (together pq D E) (meet u v) := by
  intro z k _ _ t _ bad
  rw [combined pq x y] at bad
  exact bad

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Padded.Direct.Multiple (FlexTest RawTest)
variable (pb : PolyBound bits) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq pb

theorem FlexPass.difference (left : FlexPass hh S D) (right : FlexPass hh S E)
    (x : Reports D u) (y : Reports E v) (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (meet u v)) z (clipped q z k)) := by
  rw [← combined pq x y]
  exact flex_transfer pm pq pr pb _ (left.together pq right) fast

include room ph small in
theorem FlexPass.intersection (left : FlexPass hh S D) (right : FlexPass hh S E)
    (x : Reports D u) (y : Reports E v) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (meet u v) r :=
  (left.together pq right).all pm pq room pb ph small (reports_include pq x y)

theorem RawPass.difference (left : RawPass hh S D) (right : RawPass hh S E)
    (x : Reports D u) (y : Reports E v) (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (meet u v)) z (clipped q z k)) := by
  rw [← combined pq x y]
  exact raw_transfer pm pq pr pb _ (left.together pq right) fast

include room ph small in
theorem RawPass.intersection (left : RawPass hh S D) (right : RawPass hh S E)
    (x : Reports D u) (y : Reports E v) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (meet u v) r :=
  (left.together pq right).all pm pq room pb ph small (reports_include pq x y)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
