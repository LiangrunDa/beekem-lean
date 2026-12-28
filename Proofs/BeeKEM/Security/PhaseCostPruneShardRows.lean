module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardRows
public import Proofs.BeeKEM.Security.PhaseCostPruneShardMenuMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Pack.Meter (Slicer)
open Cost (Tick)
open HeldOut (Trace)
open Teach.Meter (Catalog)

variable {m q W p : Nat} {F : Feature m q W}

def byRow (D : Feature.Program F) : Program (Menu.byRow F) :=
  fun j ↦ {
    field := D
    group := fun x ↦
      let slice := Slicer.through.take j x.log
      let code := D.run j slice.value
      ⟨code.value,slice.steps+code.steps+3⟩
    correct := fun x ↦ by simp only [Slicer.value,D.value]; rfl
  }

theorem byRow_within (D : Feature.Program F) (fast : D.Within p) :
    Within (byRow D) (Slicer.price q+p+3) := by
  intro j
  constructor
  · exact fun s xs l v ↦ (fast s xs l v).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · intro x len views
    obtain ⟨size,small⟩ := Slicer.through.limits j x.log len views
    exact Nat.add_le_add_right (Nat.add_le_add (Slicer.through_within j x.log len views)
      (fast j _ size small)) 3

variable {bits m q N W : Nat → Nat} {F : Fields bits m q N W}

def rowPrograms (V : BatchFit.Programs F) : Programs (rows F) :=
  fun z k a ↦
    let item := V z k a
    ⟨byRow item.value,item.steps+3⟩

theorem rows_ready {V : BatchFit.Programs F} (pq : PolyBound q) (ok : Greedy.Meter.Ready V) :
    Ready (rowPrograms V) := by
  obtain ⟨p,pp,fast⟩ := ok
  refine ⟨_,((Slicer.price_poly pq).add pp).add (PolyBound.const 3),?_⟩
  intro z k hk u
  obtain ⟨read,cheap⟩ := fast z k hk u
  exact ⟨Nat.add_le_add_right (read.trans (Nat.le_add_left _ _)) 3,byRow_within _ cheap⟩

theorem rows_fast {V : BatchFit.Programs F} (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ok : Greedy.Meter.Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes (rowPrograms V) r d) :=
  fast _ pm pq pW pW (pq.add (PolyBound.const 1)) (rows_ready pq ok) r d

def authors (bits m q N : Nat → Nat) : Fields bits m q N (fun z ↦ m z+2) :=
  Greedy.Meter.fields (Catalog.author m q) bits N

def authorPrograms (bits m q N : Nat → Nat) : Programs (rows (authors bits m q N)) :=
  rowPrograms (Greedy.Meter.programs (Catalog.author m q) bits N)

theorem author_ready (bits m N : Nat → Nat) (pq : PolyBound q) :
    Ready (authorPrograms bits m q N) :=
  rows_ready pq (Greedy.Meter.catalog_ready _ bits N (Catalog.author_ready m pq))

theorem author_fast (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    BatchFit.Meter.Fast (codes (authorPrograms bits m q N) 0 d) :=
  fast _ pm pq (pm.add (PolyBound.const 2)) (pm.add (PolyBound.const 2))
    (pq.add (PolyBound.const 1)) (author_ready bits m N pq) 0 d

theorem author_groups (m q : Nat → Nat) (d z : Nat) :
    groups m q (fun z ↦ m z+2) (fun z ↦ m z+2) 0 d z = (m z+2)*2 :=
  row_size m q (fun z ↦ m z+2) d z

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter
