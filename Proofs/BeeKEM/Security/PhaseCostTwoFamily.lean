module

public import Proofs.BeeKEM.Security.PhaseCostTwoPlans
public import Proofs.BeeKEM.Security.PhaseCostTwo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Pack.Labeling (two)
open Cost (Tick)
open HeldOut (Trace)
open Lottery (Short)
open Learning.Meter (TraceCode)
open Teach.Meter (Catalog)
open Greedy.Meter (Ready programs catalog_ready)

variable {m q W n p : Nat} {F : Feature m q W} (D : Feature.Program F) (k : Nat)
    (Y : Fin n → Trace m)

def adjacent (a b : Fin n) : Tick Bool :=
  let c := BatchFit.Meter.check D k (two (Y a) (Y b)) (Vector.ofFn (fun _ ↦ (0 : Fin 1)))
  ⟨!c.value,c.steps+12⟩

theorem adjacent_value (a b : Fin n) : (adjacent D k Y a b).value = Two.graph F k Y a b := by
  simp only [adjacent,BatchFit.Meter.check_eq,Two.graph,BatchFit.edge]

def edgeFee (m q W p : Nat) := BatchFit.Meter.checkPrice m q 2 1 W p+12

theorem adjacent_steps (fast : D.Within p) (len : TraceCode.Sized q Y) (a b : Fin n) :
    (adjacent D k Y a b).steps ≤ edgeFee m q W p := by
  apply Nat.add_le_add_right _ 12
  apply BatchFit.Meter.check_steps D k _ _ fast
  intro i
  unfold two
  split
  · exact len a
  · exact len b

theorem edge_poly {m q W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ edgeFee (m z) (q z) (W z) (p z)) :=
  (BatchFit.Meter.check_poly pm pq (PolyBound.const 2) (PolyBound.const 1) pW pp).add
    (PolyBound.const 12)

def algorithm : BatchFit.Meter.Code (Two.plan F) where
  field := D
  label k _ Y := solve (adjacent D k Y)
  correct k _ Y := solve_eq _ (adjacent_value D k Y)

def bound (m q n W p : Nat) := p+(1+price n (edgeFee m q W p))

theorem algorithm_within (t : Nat) (fast : D.Within p) :
    (algorithm D).Within k t (bound m q t W p) where
  field s xs l v := (fast s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (solve_steps _ (adjacent_steps D k Y fast len)).trans
    ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _))

theorem bound_poly {m q t W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound (m z) (q z) (t z) (W z) (p z)) :=
  pp.add ((PolyBound.const 1).add (price_poly pt (edge_poly pm pq pW pp)))

variable {bits m q N W : Nat → Nat} {F : Fields bits m q N W}

def codes (V : Programs F) : BatchFit.Meter.Codes (plans F) :=
  fun z k d ↦
    let D := V z k d
    ⟨algorithm D.value,D.steps+1⟩

theorem fast (V : Programs F) (pm : PolyBound m) (pq : PolyBound q) (pW : Short W)
    (ready : Ready V) : BatchFit.Meter.Fast (codes V) := by
  obtain ⟨p,pp,feature⟩ := ready
  intro t pt
  refine ⟨_,bound_poly pm pq pt pW pp,?_⟩
  intro z k hk d
  obtain ⟨read,charged⟩ := feature z k hk d
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),algorithm_within _ k (t z) charged⟩

theorem catalog_fast {b : Nat → Nat} (C : Catalog m q b W) (bits N : Nat → Nat)
    (pm : PolyBound m) (pq : PolyBound q) (pW : Short W) (ready : C.Ready) :
    BatchFit.Meter.Fast (codes (programs C bits N)) :=
  fast _ pm pq pW (catalog_ready C bits N ready)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two.Meter
