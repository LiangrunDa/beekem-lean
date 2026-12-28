module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneEdge
public import Proofs.BeeKEM.Security.PhaseCostManyExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Cost (Tick ViewBound scanBound scan_poly someOf someOf_steps)
open Lottery (Short)
open Select.Meter.Log (some_value)
open HeldOut (Trace)
open Learning.Meter (TraceCode)
open Joint.Meter
open Two.Meter (fill fill_steps fill_value fill_poly fillCost)

variable {m q L W n p : Nat} {R : Rule m q L W}

structure Program (R : Rule m q L W) where
  field : Feature.Program R.field
  group : Trace m → Tick (Fin L)
  correct : ∀ v, (group v).value = R.group v

structure Program.Within (D : Program R) (p : Nat) : Prop where
  field : D.field.Within p
  group : ∀ v, v.log.length ≤ q+1 → ViewBound v.log (q+1) → (D.group v).steps ≤ p

abbrev Entry (m q L : Nat) := Fin L × Color.Sheet m q
abbrev Cache (m q L n : Nat) := Vector (Entry m q L) n

variable (D : Program R) (k : Nat) (Y : Fin n → Trace m)

def load : Tick (Cache m q L n) :=
  fill fun a ↦
    let g := D.group (Y a)
    let t := Color.load D.field k (Y a)
    ⟨(g.value,t.value),g.steps+t.steps+4⟩

theorem load_value (a : Fin n) :
    (load D k Y).value[a.val] = (R.group (Y a),Color.sheet (Joint.limits R.field k (Y a))) := by
  simp only [load,fill_value,Vector.getElem_ofFn,D.correct,Color.load_value]

def loadCost (m q n p : Nat) := fillCost n (p+Color.loadCost m q p+4)

theorem load_steps (cheap : D.Within p) (len : TraceCode.Sized q Y) :
    (load D k Y).steps ≤ loadCost m q n p := by
  apply fill_steps
  intro a
  exact Nat.add_le_add_right (Nat.add_le_add (cheap.group _ (len a).1 (len a).2)
    (Color.load_steps D.field k _ cheap.field (len a).1 (len a).2)) 4

theorem load_poly {m q n p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ loadCost (m z) (q z) (n z) (p z)) :=
  fill_poly pn ((pp.add (Color.load_poly pm pq pp)).add (PolyBound.const 4))

def compare (W : Nat) (x y : Entry m q L) : Tick Bool :=
  if x.1 == y.1 then
    let t := someOf (Pack.Labeling.coords m q) (Prune.Meter.pair W x.2 y.2)
    ⟨t.value,t.steps+5*Color.width m q+Nat.clog 2 L+12⟩
  else ⟨false,Nat.clog 2 L+12⟩

def test (W : Nat) (T : Cache m q L n) (a b : Fin n) : Tick Bool :=
  compare W T[a.val] T[b.val]

theorem test_value (a b : Fin n) :
    (test W (load D k Y).value a b).value = graph R k Y a b := by
  simp only [test,load_value,compare,graph,some_value]
  cases R.group (Y a) == R.group (Y b) <;> rfl

def testCost (m q L W : Nat) :=
  scanBound (Color.width m q) (2 * Nat.clog 2 W + 38) + 5 * Color.width m q + Nat.clog 2 L + 12

theorem compare_steps (W : Nat) (x y : Entry m q L) :
    (compare W x y).steps ≤ testCost m q L W := by
  rw [compare]
  split
  · apply Nat.add_le_add_right _ 12
    apply Nat.add_le_add_right _ (Nat.clog 2 L)
    apply Nat.add_le_add_right _ _
    exact someOf_steps (Pack.Labeling.length_coords m q).le (fun _ _ ↦ le_rfl)
  · exact Nat.add_le_add_right (Nat.le_add_left _ _) 12

theorem test_steps (W : Nat) (T : Cache m q L n) (a b : Fin n) :
    (test W T a b).steps ≤ testCost m q L W := compare_steps W _ _

theorem test_poly {m q L W : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pL : Short L) (pW : Short W) :
    PolyBound (fun z ↦ testCost (m z) (q z) (L z) (W z)) :=
  let width := Color.width_poly pm pq
  let fee := ((PolyBound.const 2).mul pW).add (PolyBound.const 38)
  (((scan_poly width fee).add ((PolyBound.const 5).mul width)).add pL).add (PolyBound.const 12)

variable (r u : Nat) (pos : 0 < u)

def combineCost (L w : Nat) := Nat.clog 2 L + Nat.clog 2 w + 10

def run : Tick (Vector (Fin (L * Many.Exact.width r u)) n) :=
  let rows := load D k Y
  let shade := Many.Exact.Meter.solve r u pos (test W rows.value)
  let out := fill fun a : Fin n ↦
    ⟨finProdFinEquiv (rows.value[a.val].1,shade.value[a.val]),
      combineCost L (Many.Exact.width r u)⟩
  ⟨out.value,rows.steps+shade.steps+out.steps+6⟩

theorem run_value :
    (run D k Y r u pos).value = Vector.ofFn (label R r u pos k n Y) := by
  simp only [run,fill_value,load_value,Many.Exact.Meter.solve_eq r u pos _ (test_value D k Y),
    Vector.getElem_ofFn,label]

def price (m q L W n p r u : Nat) :=
  loadCost m q n p + Many.Exact.Meter.price r u n (testCost m q L W) +
    fillCost n (combineCost L (Many.Exact.width r u)) + 6

theorem run_steps (cheap : D.Within p) (len : TraceCode.Sized q Y) :
    (run D k Y r u pos).steps ≤ price m q L W n p r u := by
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add
  · exact Nat.add_le_add (load_steps D k Y cheap len)
      (Many.Exact.Meter.solve_steps r u pos _ (test_steps W _))
  · exact fill_steps fun _ ↦ le_rfl

theorem price_poly {m q L W n p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pL : Short L) (pW : Short W) (pn : PolyBound n) (pp : PolyBound p)
    (r : Nat) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (L z) (W z) (n z) (p z) r (u z)) :=
  let read := load_poly pm pq pn pp
  let solve := Many.Exact.Meter.price_poly r pu pn (test_poly pm pq pL pW)
  let colors := (PolyBound.const (r+2)).mul (Many.Meter.pow_poly pu r)
  let write := fill_poly pn ((PolyBound.add pL colors.clog_two).add (PolyBound.const 10))
  ((read.add solve).add write).add (PolyBound.const 6)

def algorithm : BatchFit.Meter.Code (plan R r u pos) where
  field := D.field
  label k _ Y := run D k Y r u pos
  correct k _ Y := run_value D k Y r u pos

theorem algorithm_within (n : Nat) (fast : D.Within p) :
    (algorithm D r u pos).Within k n (p+(1+price m q L W n p r u)) where
  field s xs l v := (fast.field s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (run_steps D k Y r u pos fast len).trans
    ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Meter
