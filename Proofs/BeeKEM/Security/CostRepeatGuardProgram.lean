module

public import Proofs.BeeKEM.Security.CostRepeatGuardRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat} (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat)

def hkAt (b : Bool) : Code (Branch (q := q) P n) :=
  fun i u r x ↦ prepare i (Path.run (Path.hkrAt (viewer e u r fill A k)) b x)

def seAt (b : Bool) : Code (Branch (q := q) P n) :=
  fun i u r x ↦ prepare i (Path.run (Path.cpaAt (viewer e u r fill A k)) b x)

def outAt : Code (Terminal (q := q) P n) :=
  fun i u r x ↦ prepare i (Path.output (viewer e u r fill A k) x)

def runHK (b : Bool) (x : Triple (Branch (q := q) P n)) : Tick Bool :=
  select (hkAt e fill A k b) x

def runSE (b : Bool) (x : Triple (Branch (q := q) P n)) : Tick Bool :=
  select (seAt e fill A k b) x

def runOutput (x : Triple (Terminal (q := q) P n)) : Tick Bool :=
  select (outAt e fill A k) x

def caseBound (q : Nat) := Path.runBound 2 (q+1) (viewBound q) + 3 * sideBound q + 6

def steps (q : Nat) := caseBound q + 5

theorem prepare_steps (i : Slot q) {x : Tick Bool}
    (h : x.steps ≤ Path.runBound 2 (q+1) (viewBound q)) :
    (prepare i x).steps ≤ caseBound q :=
  Nat.add_le_add_right (Nat.add_le_add h (Nat.mul_le_mul_left 3 (side_le i))) 6

theorem hk_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Triple (Branch (q := q) P n)) : (runHK e fill A k b x).steps ≤ steps q :=
  select_steps (f := hkAt e fill A k b)
    (fun i u r tx ↦ prepare_steps i <| Path.hkr_steps
      (viewer_bound e u r fill A k queries) (width_le i) b tx) x

theorem se_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Triple (Branch (q := q) P n)) : (runSE e fill A k b x).steps ≤ steps q :=
  select_steps (f := seAt e fill A k b)
    (fun i u r tx ↦ prepare_steps i <| Path.cpa_run_steps
      (viewer_bound e u r fill A k queries) (width_le i) b tx) x

theorem output_steps (queries : Game.QueryBound A (q+1))
    (x : Triple (Terminal (q := q) P n)) : (runOutput e fill A k x).steps ≤ steps q :=
  select_steps (f := outAt e fill A k)
    (fun i u r tx ↦ prepare_steps i <| Path.output_steps
      (viewer_bound e u r fill A k queries) (width_le i) tx) x

theorem steps_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ steps (q z)) :=
  (((Path.run_poly (PolyBound.const 2) (hq.add (PolyBound.const 1)) (view_poly hq)).add
    ((PolyBound.const 3).mul (side_poly hq))).add (PolyBound.const 6)).add (PolyBound.const 5)

structure Within (q unit bound : Nat) : Prop where
  hk : ∀ b (x : Triple (Branch (q := q) P n)), (runHK e fill A k b x).steps * unit ≤ bound
  se : ∀ b (x : Triple (Branch (q := q) P n)), (runSE e fill A k b x).steps * unit ≤ bound
  root : ∀ x : Triple (Terminal (q := q) P n), (runOutput e fill A k x).steps * unit ≤ bound

theorem within (queries : Game.QueryBound A (q+1)) (unit : Nat) :
    Within e fill A k q unit (steps q * unit) :=
  ⟨fun _ _ ↦ Nat.mul_le_mul_right _ (hk_steps e fill A k queries _ _),
   fun _ _ ↦ Nat.mul_le_mul_right _ (se_steps e fill A k queries _ _),
   fun _ ↦ Nat.mul_le_mul_right _ (output_steps e fill A k queries _)⟩

theorem uniform_time {q unit : Nat → Nat} (hq : PolyBound q) (hu : PolyBound unit) :
    ∃ bound, PolyBound bound ∧ ∀ z {P : Suite} {n : Nat} (e : P.SK ↪ Bits n) fill
      (A : Game.Player Bool (Pair.Response P n)) k, Game.QueryBound A (q z + 1) →
        Within e fill A k (q z) (unit z) (bound z) :=
  ⟨_, (steps_poly hq).mul hu, fun z _ _ e fill A k qry ↦ within e fill A k qry (unit z)⟩

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
