module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarCodes
public import Proofs.BeeKEM.Security.CoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open HeldOut (Trace)
open Lottery (Short)

inductive Method where
  | shorter (R : Nat)
  | weighted (s : Nat → Nat)

namespace Method

def Cheap : Method → Prop
  | .shorter _ => True
  | .weighted s => Cover.Logarithmic s

variable {bits m q N W : Nat → Nat} {F : Fields bits m q N W}

def accepts (z : Nat) {m q W : Nat} (F : Feature m q W) (k : Nat)
    (pool : Set (Trace m)) : Method → Prop
  | .shorter R => Few F k R pool
  | .weighted s => Small F k (s z) pool

def count (m q W : Nat → Nat) (d : Nat) : Method → Nat → Nat
  | .shorter R => fun z ↦ 2 * Neighborhood.size (m z) (q z) R
  | .weighted s => groups m q W s d

theorem bound {C : Method} (ok : C.Cheap)
    (pm : PolyBound m) (pq : PolyBound q) (pw : PolyBound W) (d : Nat) :
    PolyBound (C.count m q W d) := by
  cases C with
  | shorter R => exact poly pm pq R
  | weighted s => exact groups_poly d pm pq pw (Cover.log_iff.mp ok)

def run (F : Fields bits m q N W) (d : Nat) :
    (C : Method) → Plans bits m q N (C.count m q W d) W
  | .shorter R => fewPlans F R
  | .weighted s => plans F s d

def software (V : Programs F) (d : Nat) :
    (C : Method) → BatchFit.Meter.Codes (C.run F d)
  | .shorter R => fun z k u ↦
    ⟨Meter.quickCode (V z k u).value R,(V z k u).steps+1⟩
  | .weighted s => fun z k u ↦
    ⟨Meter.coverCode (V z k u).value _ (positive m q W s d z),(V z k u).steps+1⟩

theorem ready {C : Method} {z k : Nat} {u : Seeds bits q N z} {pool : Set (Trace (m z))}
    (ok : C.accepts z (F z k u) k pool) (d : Nat) :
    Ready (C.run F d z k u) k (trials m q (C.count m q W d) W d z)
      {v | Joint.Eligible k pool v} := by
  cases C with
  | shorter R => exact Few.ready ok
  | weighted s => exact Small.ready ok (enough m q W s d z) (positive m q W s d z)

theorem fast {C : Method} {V : Programs F} (ok : C.Cheap)
    (pm : PolyBound m) (pq : PolyBound q) (pw : PolyBound W)
    (ready : Greedy.Meter.Ready V) (d : Nat) : BatchFit.Meter.Fast (C.software V d) := by
  obtain ⟨p,pp,fee⟩ := ready
  intro n pn
  have pb := C.bound ok pm pq pw d
  cases C with
  | shorter R =>
    refine ⟨_,(pp.add (PolyBound.const 1)).add
      (Meter.quick_poly pm pq pw.clog_two pn pp R),?_⟩
    intro z k hk u
    obtain ⟨time,fast⟩ := fee z k hk u
    have paid := Meter.quick_within (V z k u).value R k (n z) fast
    exact ⟨(Nat.add_le_add_right time 1).trans (Nat.le_add_right _ _),
      fun i xs l b ↦ (paid.field i xs l b).trans (Nat.le_add_left _ _),
      fun Y h ↦ (paid.label Y h).trans (Nat.le_add_left _ _)⟩
  | weighted s =>
    refine ⟨_,(pp.add (PolyBound.const 1)).add
      (Meter.cover_poly pm pq pw.clog_two pn pp pb),?_⟩
    intro z k hk u
    obtain ⟨time,fast⟩ := fee z k hk u
    have paid := Meter.cover_within (V z k u).value (positive m q W s d z) k (n z) fast
    exact ⟨(Nat.add_le_add_right time 1).trans (Nat.le_add_right _ _),
      fun i xs l b ↦ (paid.field i xs l b).trans (Nat.le_add_left _ _),
      fun Y h ↦ (paid.label Y h).trans (Nat.le_add_left _ _)⟩

end Method

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
