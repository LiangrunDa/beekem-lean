module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardMenu
public import Proofs.BeeKEM.Security.PhaseCostPruneShardFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick ViewBound scanBound scan_poly someOf someOf_steps)
open Lottery (Short)
open Select.Meter.Log (some_value)
open HeldOut (Trace)
open Learning.Meter (TraceCode)
open Two.Meter (fill fill_steps fill_value fill_poly fillCost)
open Select.Meter (first_steps first_value)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)

variable {m q L W H B n p : Nat} {F : Feature m q W} {M : Menu m q L W H}

abbrev Program (M : Menu m q L W H) := ∀ i, Shard.Meter.Program (M.rule i)

def Within (V : Program M) (p : Nat) := ∀ i, (V i).Within p

section Check

variable (D : Feature.Program F) (k : Nat) (Y : Fin n → Trace m)
    (c : Vector (Fin B) n)

def step (a b : Fin n) : Tick Bool :=
  if c[a.val] = c[b.val] then
    let hit := Prune.Meter.check D k Y a b
    ⟨!hit.value,hit.steps+Nat.clog 2 B+8⟩
  else ⟨true,Nat.clog 2 B+8⟩

theorem step_value (a b : Fin n) : (step D k Y c a b).value =
    (!edge F k (Y a) (Y b) || decide (c[a.val] ≠ c[b.val])) := by
  by_cases eq : c[a.val] = c[b.val] <;> simp [step,eq,Prune.Meter.check_value]

theorem step_steps (fast : D.Within p) (len : TraceCode.Sized q Y) (a b : Fin n) :
    (step D k Y c a b).steps ≤ Prune.Meter.checkCost m q W p+Nat.clog 2 B+8 := by
  rw [step]
  split
  · exact Nat.add_le_add_right
      (Nat.add_le_add_right (Prune.Meter.check_steps D k Y fast len a b) _) _
  · exact Nat.add_le_add_right (Nat.le_add_left _ _) _

def check : Tick Bool := testAll n fun a ↦ testAll n (step D k Y c a)

theorem check_value (c : Fin n → Fin B) :
    (check D k Y (Vector.ofFn c)).value = passes F k Y c := by
  simp only [check,testAll_value,step_value,Vector.getElem_ofFn,passes]

def checkCost (m q n B W p : Nat) :=
  testBound n (testBound n (Prune.Meter.checkCost m q W p+Nat.clog 2 B+8))

theorem check_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (check D k Y c).steps ≤ checkCost m q n B W p := by
  apply testAll_steps
  intro a
  exact testAll_steps (step_steps D k Y c fast len a)

theorem check_poly {m q n B W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pB : Short B) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ checkCost (m z) (q z) (n z) (B z) (W z) (p z)) :=
  let hit := Prune.Meter.check_poly pm pq pW pp
  test_poly pn (test_poly pn ((hit.add pB).add (PolyBound.const 8)))

end Check

variable (V : Program M) (r u : Nat) (pos : 0 < u) (k : Nat) (Y : Fin n → Trace m)

def run : Tick (Vector (Fin (L * Many.Exact.width r u)) n) :=
  let data := fill fun i ↦ Shard.Meter.run (V i) k Y r u pos
  let good := Select.Meter.first (fun i : Fin H ↦ check (V M.fallback).field k Y data.value[i.val])
    (List.finRange H)
  let i := good.value.getD M.fallback
  ⟨data.value[i.val],data.steps+good.steps+3*H+8⟩

theorem run_value :
    (run V r u pos k Y).value = Vector.ofFn (M.label r u pos k n Y) := by
  simp only [run,fill_value,first_value,Vector.getElem_ofFn,Shard.Meter.run_value,check_value]
  rfl

def price (m q n L W H p r u : Nat) :=
  fillCost H (Shard.Meter.price m q L W n p r u)+
    scanBound H (checkCost m q n (L * Many.Exact.width r u) W p)+3*H+8

theorem run_steps (fast : Within V p) (len : TraceCode.Sized q Y) :
    (run V r u pos k Y).steps ≤ price m q n L W H p r u := by
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add_right _ (3*H)
  apply Nat.add_le_add
  · apply fill_steps
    exact fun i ↦ Shard.Meter.run_steps (V i) k Y r u pos (fast i) len
  · apply first_steps List.length_finRange.le
    exact fun i _ ↦ check_steps _ k Y _ (fast M.fallback).field len

theorem price_poly {m q n L W H p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pL : PolyBound L) (pW : Short W) (pH : PolyBound H)
    (pp : PolyBound p) (r : Nat) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (n z) (L z) (W z) (H z) (p z) r (u z)) :=
  let base := Shard.Meter.price_poly pm pq pL.clog_two pW pn pp r pu
  let colors := pL.mul ((PolyBound.const (r+2)).mul (Many.Meter.pow_poly pu r))
  let tests := check_poly pm pq pn colors.clog_two pW pp
  (((fill_poly pH base).add (scan_poly pH tests)).add
    ((PolyBound.const 3).mul pH)).add (PolyBound.const 8)

def algorithm : BatchFit.Meter.Code (M.plan r u pos) where
  field := (V M.fallback).field
  label k _ Y := run V r u pos k Y
  correct k _ Y := run_value V r u pos k Y

theorem algorithm_within (n : Nat) (fast : Within V p) :
    (algorithm V r u pos).Within k n (p+(1+price m q n L W H p r u)) where
  field s xs l v := ((fast M.fallback).field s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (run_steps V r u pos k Y fast len).trans
    ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter
