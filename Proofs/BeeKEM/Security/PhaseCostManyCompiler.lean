module

public import Proofs.BeeKEM.Security.PhaseCostManyRule
public import Proofs.BeeKEM.Security.PhaseCostMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick)
open Lottery (Short)

variable {m q W p : Nat} {F : Feature m q W}

def pairProgram (D : Feature.Program F) : Program (pairs F) where
  field := D
  run k _ Y := Two.Meter.adjacent D k Y
  correct k _ Y := Two.Meter.adjacent_value D k Y

theorem pairProgram_within (D : Feature.Program F) (k n : Nat) (fast : D.Within p) :
    (pairProgram D).Within k n (p+Two.Meter.edgeFee m q W p) where
  field s xs l v := (fast s xs l v).trans (Nat.le_add_right _ _)
  run Y len a b := (Two.Meter.adjacent_steps D k Y fast len a b).trans (Nat.le_add_left _ _)

def pairCompilerOfShort {m q W : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pW : Short W) :
    Compiler (m := m) (q := q) (W := W) (fun _ ↦ pairs) where
  make _ := pairProgram
  poly _ _ _ pp :=
    ⟨_,pp.add (Two.Meter.edge_poly pm pq pW pp),fun _ {_} D k fast ↦
      pairProgram_within D k _ fast⟩

def pairCompiler {m q W : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pW : PolyBound W) :
    Compiler (m := m) (q := q) (W := W) (fun _ ↦ pairs) :=
  pairCompilerOfShort pm pq pW.clog_two

variable {R : Rule m q W} (D : Program R) (r u : Nat) (pos : 0 < u)

def algorithm : BatchFit.Meter.Code (plan R r u pos) where
  field := D.field
  label k n Y := solve r u pos (D.run k n Y)
  correct k n Y := solve_eq r u pos _ (D.correct k n Y)

def bound (r u n p : Nat) := p+(1+price r u n p)

theorem algorithm_within (k n : Nat) (fast : D.Within k n p) :
    (algorithm D r u pos).Within k n (bound r u n p) where
  field s xs l v := (fast.field s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (solve_steps r u pos _ (fast.run Y len)).trans
    ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _))

theorem bound_poly (r : Nat) {u n p : Nat → Nat} (pu : PolyBound u)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound r (u z) (n z) (p z)) :=
  pp.add ((PolyBound.const 1).add (price_poly r pu pn pp))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter
