module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)

variable {m q : Nat} {xs : List (Query (User m))}

def scan : List (Query (User m)) → Tick Nat
  | [] => ⟨0,1⟩
  | a::rs =>
    let t := scan rs
    ⟨t.value + if a.isAdd then 1 else 0,t.steps+5⟩

theorem scan_value (xs : List (Query (User m))) :
    (scan xs).value = addCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [scan,addCount,List.countP_cons]
    change (scan xs).value + _ = addCount xs + _
    rw [ih]

theorem scan_steps (xs : List (Query (User m))) :
    (scan xs).steps = 5*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scan,List.length_cons,ih]
    omega

def index (t : Trace m) : Tick (Fin (m+1)) :=
  let count := scan t.log
  ⟨⟨min count.value m,by omega⟩,count.steps+5⟩

theorem index_eq (t : Trace m) : (index t).value = grade t := by
  exact Fin.ext (by simp only [index,grade,scan_value])

def program (m q : Nat) : Shard.Meter.Program (rule m q) :=
  ⟨Feature.Recovery.program m q,index,index_eq⟩

theorem within (m q : Nat) : (program m q).Within (Feature.Recovery.price q) := by
  refine ⟨Feature.Recovery.within m q,fun t len _ ↦ ?_⟩
  simp only [program,index,scan_steps,Feature.Recovery.price]
  omega

section

variable {bits m q N : Nat → Nat}

def programs (bits m q N : Nat → Nat) : Shard.Meter.Programs (rules bits m q N) :=
  fun z _ _ ↦ ⟨program (m z) (q z),4⟩

theorem ready (bits m N : Nat → Nat) (pq : PolyBound q) :
    Shard.Meter.Ready (programs bits m q N) := by
  refine ⟨_,Feature.Recovery.price_poly pq,fun z _ _ _ ↦ ⟨?_,within _ _⟩⟩
  change 4 ≤ Feature.Recovery.price (q z)
  unfold Feature.Recovery.price
  omega

theorem classes_poly (pm : PolyBound m) : PolyBound (classes m) :=
  pm.add (PolyBound.const 1)

theorem fields_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (fields m q) :=
  Feature.Recovery.width_poly pm pq

def directory (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  Shard.Unary.directory (programs bits m q (fun _ ↦ 1)) pm pq
    (classes_poly pm) (fields_poly pm pq) (ready _ _ _ pq)

end

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
