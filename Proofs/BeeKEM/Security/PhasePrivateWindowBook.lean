module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastMain
public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditIntervals

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

structure Book (m q L W : Nat → Nat) where
  positive : ∀ z, 0 < L z
  rows : Nat → ∀ z, Nat → Online (m z) (q z) (L z)
  field : Nat → ∀ z, Nat → Feature (m z) (q z) (W z)
  routine : ∀ j z a, Tick (Pack.Meter.Routine (rows j z a))
  read : ∀ j z a, Tick (Feature.Program (field j z a))

namespace Book

def fixed (H : Traffic.ScanRows.Family m q L W) : Book m q L W where
  positive := H.positive
  rows _ := H.rows
  field _ := H.field
  routine _ := H.routine
  read _ := H.read

variable (H : Book m q L W)

def Fast : Prop :=
  ∃ p u, PolyBound p ∧ PolyBound u ∧ ∀ j z a, 1 ≤ a →
    (H.routine j z a).steps ≤ u z ∧ (H.read j z a).steps ≤ p z ∧
    (H.routine j z a).value.Within (u z) ∧ (H.read j z a).value.Within (p z)

theorem fixed_fast {T : Traffic.ScanRows.Family m q L W} (ready : T.Fast) : (fixed T).Fast := by
  obtain ⟨p,u,pp,pu,ok⟩ := ready
  exact ⟨p,u,pp,pu,fun _ ↦ ok⟩

variable (P bits h) (j : Nat)

def choices : ByKey.Original P bits m q h (fun _ ↦ 1) L :=
  fun z k _ ↦ install (P z) (h z) (H.positive z) (H.field j z (clipped q z k))
    (H.rows j z (clipped q z k))

theorem stable (z k : Nat) :
    H.choices P bits h j z k = H.choices P bits h j z (cap (q z+1) k) := by
  funext d
  simp only [choices,clipped,Cap.idempotent]

theorem reads (X : Derived.Actors P bits m q) :
    ByKey.Reads (cuts q) (ByKey.lift (H.choices P bits h j)) X :=
  ByKey.reads_all _ _ _ fun _ _ _ _ ↦ rfl

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
