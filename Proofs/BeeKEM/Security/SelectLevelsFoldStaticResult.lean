module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticLow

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

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

def FlexLow (hh : ∀ z, 0 < h z) (S : Setup P bits) (pm : PolyBound m) (pq : PolyBound q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q),
    Transfer.FlexFixed (fullCheck pm pq) w C.player → Low (Many.flexWeights hh S C.player) w

theorem flex_low (low : FlexLow hh S pm pq) :
    Transfer.FlexPass hh S (fullCheck pm pq) := by
  apply Transfer.flex_approximate pm pq ok.bits
  intro C w yes a
  obtain ⟨L,pL,fit⟩ := (low C w yes).approximate pm pq
    (Transfer.flex_zero (hh := hh) (S := S) C w yes) a
  exact ⟨_,flex_prices pm pq room ok pL sec,fit⟩

include ph small

theorem flex_target (pL : PolyBound L) :
    FlexAll hh S m q ↔ Transfer.FlexTarget hh S (CountTests.residual m q L) :=
  (flex_prices pm pq room ok pL sec).full pm pq room ok.bits ph small (includes pm pq)

theorem flex_reduce (low : FlexLow hh S pm pq) :
    FlexAll hh S m q ↔ Transfer.FlexTarget hh S (CountTests.denied m q) :=
  (flex_low pm pq room ok sec low).full pm pq room ok.bits ph small (full_inc pm pq)

theorem flex_bounded (few : PolyBound (CountTests.limit q)) :
    FlexAll hh S m q ↔ Transfer.FlexTarget hh S (CountTests.denied m q) := by
  rw [← CountTests.short_eq]
  exact flex_target pm pq room ok ph small sec few

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

def RawLow (hh : ∀ z, 0 < h z) (S : Setup P bits) (pm : PolyBound m) (pq : PolyBound q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q),
    Transfer.RawFixed (fullCheck pm pq) w C.player → Low (Many.rawWeights hh S C.player q) w

theorem raw_low (low : RawLow hh S pm pq) :
    Transfer.RawPass hh S (fullCheck pm pq) := by
  apply Transfer.raw_approximate pm pq ok.bits
  intro C w yes a
  obtain ⟨L,pL,fit⟩ := (low C w yes).approximate pm pq
    (Transfer.raw_zero (hh := hh) (S := S) C w yes) a
  exact ⟨_,raw_prices pm pq room ok pL sec out,fit⟩

include ph small

theorem raw_target (pL : PolyBound L) :
    RawAll hh S m q ↔ Transfer.RawTarget hh S (CountTests.residual m q L) :=
  (raw_prices pm pq room ok pL sec out).full pm pq room ok.bits ph small (includes pm pq)

theorem raw_reduce (low : RawLow hh S pm pq) :
    RawAll hh S m q ↔ Transfer.RawTarget hh S (CountTests.denied m q) :=
  (raw_low pm pq room ok sec out low).full pm pq room ok.bits ph small (full_inc pm pq)

theorem raw_bounded (few : PolyBound (CountTests.limit q)) :
    RawAll hh S m q ↔ Transfer.RawTarget hh S (CountTests.denied m q) := by
  rw [← CountTests.short_eq]
  exact raw_target pm pq room ok ph small sec out few

end

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
