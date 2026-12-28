module

public import Proofs.BeeKEM.Security.PhaseCostPruneShard
public import Proofs.BeeKEM.Security.PhaseCostTeachCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Meter

open Cost (Tick)
open Teach.Meter (Catalog)

variable {bits m q N L W : Nat → Nat} {R : Rules bits m q N L W}

abbrev Programs (R : Rules bits m q N L W) := ∀ z k d, Tick (Program (R z k d))

def Ready (V : Programs R) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d,
    (V z k d).steps ≤ p z ∧ (V z k d).value.Within (p z)

def codes (V : Programs R) (r d : Nat) : BatchFit.Meter.Codes (plans R r d) :=
  fun z k a ↦
    let D := V z k a
    ⟨algorithm D.value r _ (limit_pos m q L W r d z),D.steps+1⟩

theorem fast (V : Programs R) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (pW : PolyBound W) (ready : Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes V r d) := by
  obtain ⟨p,pp,feature⟩ := ready
  intro t pt
  have price := price_poly pm pq pL.clog_two pW.clog_two pt pp r (limit_poly pm pq pL pW r d)
  refine ⟨_,pp.add ((PolyBound.const 1).add price),?_⟩
  intro z k hk a
  obtain ⟨read,paid⟩ := feature z k hk a
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),
    algorithm_within _ k r _ (limit_pos m q L W r d z) (t z) paid⟩

variable {C : Teach.Plans bits m q N L W}

def fromCode (U : Teach.Meter.Codes C) : Programs (fromTeach C) :=
  fun z k a ↦
    let t := U z k a
    ⟨⟨t.value.field,t.value.group,t.value.group_value⟩,t.steps+3⟩

theorem fromCode_ready {U : Teach.Meter.Codes C} (fee : Teach.Meter.Fast U) :
    Ready (fromCode U) := by
  obtain ⟨p,pp,fast⟩ := fee
  refine ⟨_,pp.add (PolyBound.const 3),?_⟩
  intro z k hk a
  obtain ⟨read,cheap⟩ := fast z k hk a
  exact ⟨Nat.add_le_add_right read 3,fun s xs l v ↦ (cheap.field s xs l v).trans
    (Nat.le_add_right _ _),fun x l v ↦ (cheap.group x l v).trans (Nat.le_add_right _ _)⟩

def programs (C : Catalog m q L W) (bits N : Nat → Nat) :
    Programs (fromTeach (C.plans bits N)) :=
  fromCode (C.codes bits N)

theorem catalog_ready {C : Catalog m q L W} (bits N : Nat → Nat) (ok : C.Ready) :
    Ready (programs C bits N) := fromCode_ready (C.fast bits N ok)

theorem catalog_fast {C : Catalog m q L W} (bits N : Nat → Nat)
    (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) (pW : PolyBound W)
    (ok : C.Ready) (r d : Nat) :
    BatchFit.Meter.Fast (codes (programs C bits N) r d) :=
  fast _ pm pq pL pW (catalog_ready bits N ok) r d

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Meter
