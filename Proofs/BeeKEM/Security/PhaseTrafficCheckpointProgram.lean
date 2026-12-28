module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

open Learning.Teach.Meter.Group (targetRow targetRow_within locateCost locate_poly)
open Oracle.RandomBits (SameTraining)
open Phase.Auto (Cuts)

section One

variable {m q W p : Nat} {F : Feature m q W}

def program (D : Feature.Program F) : Shard.Meter.Program (rule F) :=
  ⟨D,(targetRow m q).run,(targetRow m q).correct⟩

def price (q p : Nat) := p + (locateCost q + 2)

theorem within {D : Feature.Program F} (ok : D.Within p) :
    (program D).Within (price q p) := by
  constructor
  · intro i xs len views
    exact (ok i xs len views).trans (Nat.le_add_right _ _)
  intro t len views
  exact (targetRow_within m q t len views).trans (Nat.le_add_left _ _)

end One

variable {P : Nat → Suite} {bits m q N W h p : Nat → Nat}
    {J : Cuts q N} {F : Names.Fields m q W}

def rules (bits N : Nat → Nat) (F : Names.Fields m q W) :
    Shard.Rules bits m q N (fun z ↦ q z+2) W :=
  fun z k _ ↦ rule (F z k)

def programs (bits N : Nat → Nat) (V : Codes F) : Shard.Meter.Programs (rules bits N F) :=
  fun z k _ ↦ ⟨program (V z k).value,(V z k).steps+1⟩

theorem ready (bits N : Nat → Nat) (pq : PolyBound q) {V : Codes F} (ok : Fast V) :
    Shard.Meter.Ready (programs bits N V) := by
  obtain ⟨u,pu,run⟩ := ok.timed
  refine ⟨fun z ↦ price (q z) (u z),pu.add ((locate_poly pq).add (PolyBound.const 2)),?_⟩
  intro z k hk _
  obtain ⟨build,call⟩ := run z k hk
  exact ⟨Nat.add_le_add build (show 1 ≤ locateCost (q z)+2 by omega),within call⟩

def base (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Classes.base (programs bits N V) pm pq (pq.add (PolyBound.const 2)) ok.width
    (ready bits N pq ok)

def directory (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) :=
  Filtered.Meter.wrap pm pq (base bits N pm pq V ok)

theorem sameTraining (bits N : Nat → Nat) {J : Cuts q N} (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (ok : Fast V) (i d : Nat) :
    SameTraining (directory bits N pm pq V ok i d).plan J P h :=
  Filtered.Classes.sameTraining (programs bits N V) pm pq (pq.add (PolyBound.const 2))
    ok.width (ready bits N pq ok) i d

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
