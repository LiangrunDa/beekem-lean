module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetMask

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_static (a : TaggedRun P bits m q) (fixed : Static a.flags) (sparse : ActiveSparse S)
    (sec : Checks S q ((single a.flags q).flex (Spot.always m q) pm pq S a.C)) :
    Residual.Close (fun z _ ↦ totalFlex hh S a.C.player z 1)
      (fun z _ ↦ flexEvent hh S a.C (event (audit pm pq a.C.d)) z 1) := by
  have link := (single a.flags q).flex_close (hh := hh) pm pq room ok a.C sparse sec
  rw [static_miss fixed pm pq] at link
  let B := Reads.book pm pq a.flags
  have near := close_trans link ((B.decomposition a.C.d).flex_active pm pq room sparse a.C)
  have miss : Residual.Close (fun z _ ↦ totalFlex hh S a.C.player z 1)
      (fun z _ ↦ flexEvent hh S a.C (overdue a.C.d) z 1) := by
    simp only [B.flex_pending a.C] at near
    exact at_one (g := flexEvent hh S a.C (overdue a.C.d))
      (u := flexEvent hh S a.C (B.gap a.C.d (Slice.clear a.C.d))) near (flex_zero pm pq a.ordered)
  exact close_trans miss (one_close ((Pinned.Ancestry.real pm pq a.C.d).flex_active
    pm pq room sparse a.C)).symm

theorem raw_static (a : PlainRun P bits m q) (fixed : Static a.flags) (sparse : ActiveSparse S)
    (sec : Checks S q ((single a.flags q).raw (Spot.always m q) pm pq S a.C))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((single a.flags q).root (Spot.always m q) pm pq S a.C)) :
    Residual.Close (fun z _ ↦ totalRaw m q h hh S a.C.player z 1)
      (fun z _ ↦ rawEvent hh S a.C (event (audit pm pq a.C.d)) z 1) := by
  have link := (single a.flags q).raw_close (hh := hh) pm pq room ok a.C sparse sec out
  rw [static_miss fixed pm pq] at link
  let B := Reads.book pm pq a.flags
  have near := close_trans link ((B.decomposition a.C.d).raw_active pm pq room sparse a.C)
  have miss : Residual.Close (fun z _ ↦ totalRaw m q h hh S a.C.player z 1)
      (fun z _ ↦ rawEvent hh S a.C (overdue a.C.d) z 1) := by
    simp only [B.raw_pending a.C] at near
    exact at_one (g := rawEvent hh S a.C (overdue a.C.d))
      (u := rawEvent hh S a.C (B.gap a.C.d (Slice.clear a.C.d))) near (raw_zero pm pq a.ordered)
  exact close_trans miss (one_close ((Pinned.Ancestry.real pm pq a.C.d).raw_active
    pm pq room sparse a.C)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
