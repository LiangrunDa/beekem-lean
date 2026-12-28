module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsSmall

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def Verified {d : Target.Selectors m q} (B : Split d) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, event B.accept z k t →
    Safe (height (expanded m q) z) (B.table z (Spot.label d B.G z k t)) (shift d z).2.2.1 t

theorem Verified.cell {B : Split d} (yes : Verified B) (j : Pinned.Choice B.G) :
    Clear d (fun z ↦ B.table z (j z)) (Pinned.cell d B.G B.accept j) := by
  intro z k pos lim t good
  rw [Pinned.event_cell] at good
  have ok := yes z k pos lim t good.1
  rw [good.2] at ok
  exact ok

include room ok

theorem Verified.flex (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (C : FlexCase P bits m q) (B : Split C.d) (yes : Verified B) :
    UniformSmall (fun z k ↦ magnitude (flexEvent hh S C (event B.accept)) z (clipped q z k)) := by
  obtain ⟨w,r,high⟩ := B.peak_cell (flexScore hh S C) (flex_additive hh S C)
  have small := (flex_plan C B w r).small (hh := hh) pm pq room ok sec (yes.cell r)
  exact ⟨_,small.mul_poly B.G.poly,high⟩

theorem Verified.raw (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (C : RawCase P bits m q) (B : Split C.d) (yes : Verified B) :
    UniformSmall (fun z k ↦ magnitude (rawEvent hh S C (event B.accept)) z (clipped q z k)) := by
  obtain ⟨w,r,high⟩ := B.peak_cell (rawScore hh S C) (raw_additive hh S C)
  have small := (raw_plan C B w r).small (hh := hh) pm pq room ok sec out (yes.cell r)
  exact ⟨_,small.mul_poly B.G.poly,high⟩

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
