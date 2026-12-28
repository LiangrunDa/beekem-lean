module

public import Proofs.BeeKEM.Security.PhaseCostJointTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Teach (Plan Plans)
open Teach.Meter (Code Codes Fast)

open Compile (Checker)
open Teach.Closure.Meter (policy effort emit emit_steps emit_within)

variable {m q B W t p b : Nat} {C : Teach.Plan m q B W}

def filterOne (k : Nat) (v : Trace m) : Tick (Trace m) :=
  let result := (Checker.score m k).run v
  ⟨if result.value then v else {v with log := []},result.steps+4⟩

theorem filterOne_value (k : Nat) (v : Trace m) : (filterOne k v).value = screen k v := by
  simp only [filterOne,Checker.correct,screen]

def filterBoth (k : Nat) (Y : Fin t → Pair m) : Tick (Fin (t*2) → Trace m) :=
  Cost.Path.table fun r ↦
    let z : Fin t × Fin 2 := finProdFinEquiv.symm r
    let out := filterOne k (Y z.1 (z.2 == 1))
    ⟨out.value,out.steps+8⟩

theorem filterBoth_value (k : Nat) (Y : Fin t → Pair m) :
    (filterBoth k Y).value = combine k Y := by
  simp only [filterBoth,table_value,filterOne_value]
  rfl

def filterCost (q t : Nat) :=
  fillBound (t*2) (Cost.checkBound (q+1) (q+1)+2+4+8)

theorem filterBoth_steps (k : Nat) {Y : Fin t → Pair m} (ok : ∀ i, Sized q (Y i)) :
    (filterBoth k Y).steps ≤ filterCost q t := by
  apply table_steps
  intro r
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add_right _ 4
  exact Checker.score_within _ (ok _ _).1 (ok _ _).2

theorem filterBoth_log (k : Nat) {Y : Fin t → Pair m} (ok : ∀ i, Sized q (Y i)) :
    TraceCode.Sized q (filterBoth k Y).value := by
  rw [filterBoth_value]
  intro r
  let z : Fin t × Fin 2 := finProdFinEquiv.symm r
  have h := ok z.1 (z.2 == 1)
  change (screen k (Y z.1 (z.2 == 1))).log.length ≤ q+1 ∧
    ViewBound (screen k (Y z.1 (z.2 == 1))).log (q+1)
  unfold screen
  split
  · exact h
  simp [Cost.ViewBound]

theorem filter_poly {q t : Nat → Nat} (pq : PolyBound q) (pt : PolyBound t) :
    PolyBound (fun z ↦ filterCost (q z) (t z)) :=
  let n := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  fill_poly (pt.mul two)
    ((((Cost.check_poly n n).add two).add (PolyBound.const 4)).add (PolyBound.const 8))

variable (P : Suite) (h k : Nat) (D : Tick (Code C)) (A : Tick (Fin t → Pair m))
    {Y : Fin t → Pair m} (same : A.value = Y)

theorem policy_eq (C : Teach.Plan m q B W) (Y : Fin t → Pair m) :
    policy false P h C (combine k Y) = learn P h C k Y := rfl

def compile : Tick (Routine (learn P h C k Y)) :=
  let logs := filterBoth k A.value
  let agree := (filterBoth_value k A.value).trans (congrArg (combine k) same)
  let out := emit false P h D logs agree
  ⟨out.value,A.steps+out.steps+2⟩

def price (m q t B W p b : Nat) :=
  b+effort m q (t*2) B W p (filterCost q t)+2

theorem compile_steps (load : D.steps ≤ p) (fast : D.value.Within p)
    (read : A.steps ≤ b) (len : ∀ i, Sized q (A.value i)) :
    (compile P h k D A same).steps ≤ price m q t B W p b :=
  Nat.add_le_add_right (Nat.add_le_add read
    (emit_steps false P h D _ ((filterBoth_value k A.value).trans (congrArg (combine k) same))
      load fast (filterBoth_steps k len) (filterBoth_log k len))) 2

theorem compile_within (fast : D.value.Within p) (b : Nat) :
    (compile P h k D A same).value.Within (price m q t B W p b) :=
  Teach.Closure.Meter.install_within false P h D.value _ ((Teach.Closure.Meter.train_value
    D.value (filterBoth k A.value).value).trans (congrArg (fun ys ↦
      (Teach.Closure.data C ys).train) ((filterBoth_value k A.value).trans
        (congrArg (combine k) same)))) fast
    (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

theorem price_poly {m q t B W p b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ price (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  let load := Teach.Closure.Meter.effort_poly pm pq (pt.mul (PolyBound.const 2)) pB pW pp
    (filter_poly pq pt)
  (pb.add load).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter
