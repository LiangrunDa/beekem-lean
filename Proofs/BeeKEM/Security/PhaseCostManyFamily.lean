module

public import Proofs.BeeKEM.Security.PhaseLearningManyFamily
public import Proofs.BeeKEM.Security.PhaseCostManyCompiler

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick)
open Lottery (Short)

variable {bits m q N W : Nat → Nat} {R : Rules bits m q N W}

def codes (V : Programs R) (r d : Nat) : BatchFit.Meter.Codes (plans R r d) :=
  fun z k a ↦
    let D := V z k a
    ⟨algorithm D.value r _ (limit_pos m q W r d z),D.steps+1⟩

theorem fast (V : Programs R) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes V r d) := by
  intro t pt
  obtain ⟨p,pp,feature⟩ := ready t pt
  refine ⟨_,bound_poly r (limit_poly pm pq pW r d) pt pp,?_⟩
  intro z k hk a
  obtain ⟨read,charged⟩ := feature z k hk a
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),
    algorithm_within _ r _ (limit_pos m q W r d z) k (t z) charged⟩

variable {C : Build m q W} {F : Fields bits m q N W}

theorem Compiler.fast (A : Compiler C) {V : BatchFit.Programs F}
    (pm : PolyBound m) (pq : PolyBound q) (pW : PolyBound W)
    (ready : Greedy.Meter.Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes (A.programs V) r d) :=
  Meter.fast _ pm pq pW (A.ready ready) r d

theorem pairs_fast {V : BatchFit.Programs F}
    (pm : PolyBound m) (pq : PolyBound q) (pW : PolyBound W)
    (ready : Greedy.Meter.Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes ((pairCompiler pm pq pW).programs V) r d) :=
  (pairCompiler pm pq pW).fast pm pq pW ready r d

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter
