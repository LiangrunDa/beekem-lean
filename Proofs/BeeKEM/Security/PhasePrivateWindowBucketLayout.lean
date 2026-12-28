module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketProgram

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

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

structure Layout (m q r n W : Nat → Nat) where
  field : ∀ z, Fin (count r z) → Nat → Feature (m z) (q z) (W z)
  groups : ∀ z, Fin (count r z) → Nat → Buckets (m z) (q z) (n z)
  mode : ∀ z, Fin (count r z) → Nat → Fin (n z) → Bool
  compile : ∀ z j k, Tick (Mixed.Program (field z j k) (groups z j k) (mode z j k))

def coinCount (n : Nat → Nat) (z : Nat) := chunk (n z)*n z

theorem coin_poly (pn : PolyBound n) : PolyBound (coinCount n) := (chunk_poly pn).mul pn

def loss (n a : Nat → Nat) (b z : Nat) := price (n z) (a z) b

theorem loss_pos (n a : Nat → Nat) (b z : Nat) : 0 < loss n a b z := price_pos ..

namespace Layout

variable (V : Layout m q r n W)

def Fast : Prop :=
  ∃ p, PolyBound p ∧ ∀ z j k, 1 ≤ k →
    (V.compile z j k).steps ≤ p z ∧ (V.compile z j k).value.Within (p z)

def sampler : Sampler m q r (coinCount n) (fun _ ↦ 1) W where
  positive _ := Nat.zero_lt_one
  field := V.field
  rows z j k := table (V.groups z j k) (coins (V.mode z j k))
  read z j k := ⟨(V.compile z j k).value.field,(V.compile z j k).steps+1⟩
  program z j k v := ⟨run (V.compile z j k).value v,(V.compile z j k).steps+1⟩

theorem cheap (pn : PolyBound n) (fast : V.Fast) : V.sampler.Fast := by
  obtain ⟨p,pp,ok⟩ := fast
  refine ⟨_,_,pp.add (PolyBound.const 1), (pp.add (PolyBound.const 1)).add (cost_poly pp pn),?_⟩
  intro z j k hk
  obtain ⟨setup,fee⟩ := ok z j k hk
  refine ⟨Nat.add_le_add_right setup _,?_,?_⟩
  · exact fun i xs len views ↦ (fee.field i xs len views).trans (Nat.le_add_right _ _)
  intro v
  have tested := run_fast _ v fee
  exact ⟨(Nat.add_le_add_right setup 1).trans (Nat.le_add_right _ _),
    ⟨fun i x ↦ (tested.initial i x).trans (Nat.le_add_left _ _),
      fun i l xs len views ↦ (tested.read i l xs len views).trans (Nat.le_add_left _ _)⟩⟩

def Fits (a : Nat → Nat) (b z : Nat) (j : Fin (count r z)) (k : Nat)
    (t : Transcript (User (m z))) : Prop :=
  Mixed.Few (V.mode z j k) (V.groups z j k) (limits (V.field z j k) k t) (a z) b

theorem dense (a : Nat → Nat) (b z : Nat) (j : Fin (count r z)) (k : Nat)
    (t : Transcript (User (m z))) (rep : Replayed t) (ok : V.Fits a b z j k t) :
    Dense (loss n a b z) (V.sampler.probe z j k t) := by
  refine sample (F := V.field z j k) (a := k) (t := t) (V.groups z j k)
    (coins (V.mode z j k)) _ (loss_pos n a b z) (few ok) ?_
  intro v yes
  exact (V.sampler.probe_iff z j k t v).mpr ⟨0,yes.valid rep⟩

end Layout

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
