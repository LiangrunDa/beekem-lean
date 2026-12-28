module

public import Proofs.BeeKEM.Security.PhaseCostTeachFamily
public import Proofs.BeeKEM.Security.PhaseLearningClosurePlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter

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
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Teach.Meter (Code Codes Fast compareCost)
open Pack (Labeling Feature)
open Pack.Labeling (Cells Cache sameLog)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)

variable {m q B W t p a b : Nat} {α : Type}

def grid (f : Fin a → Fin b → Tick α) : Tick (Vector (Vector α b) a) :=
  let r := Cost.Path.table fun i ↦ Cost.Path.table (f i)
  ⟨Vector.ofFn fun i ↦ Vector.ofFn (r.value i),r.steps + a * (3*b+4) + 2⟩

theorem grid_value (f : Fin a → Fin b → Tick α) :
    (grid f).value = Vector.ofFn fun i ↦ Vector.ofFn fun j ↦ (f i j).value := by
  simp only [grid,table_value]

def gridPrice (a b p : Nat) := fillBound a (fillBound b p) + a * (3*b+4) + 2

theorem grid_steps {f : Fin a → Fin b → Tick α} (cost : ∀ i j, (f i j).steps ≤ p) :
    (grid f).steps ≤ gridPrice a b p :=
  Nat.add_le_add_right (Nat.add_le_add_right (table_steps fun i ↦ table_steps (cost i)) _) _

theorem grid_poly {a b p : Nat → Nat} (pa : PolyBound a) (pb : PolyBound b)
    (pp : PolyBound p) : PolyBound (fun z ↦ gridPrice (a z) (b z) (p z)) :=
  ((fill_poly pa (fill_poly pb pp)).add
    (pa.mul (((PolyBound.const 3).mul pb).add (PolyBound.const 4)))).add (PolyBound.const 2)

structure RowData (m q B W : Nat) where
  group : Fin B
  word : Wide.Slot q → Fin W
  target : Wide.Slot q → Bool
  prior : Wide.Slot q → Wide.Slot q → Bool
  initial : Wide.Slot q → User m → Bool

abbrev Store (m q B W t : Nat) := Fin t → RowData m q B W

variable {S : Labeling (Fin t) m q B} (R : Store m q B W t)

structure Represents (S : Labeling (Fin t) m q B) : Prop where
  group : ∀ i, (R i).group = S.group i
  view : ∀ i s, Feature.key m ((R i).word s) = S.view i s
  target : ∀ i s, (R i).target s = Common.target S.use (S.trace i).log s
  prior : ∀ i j s, (R i).prior j s = Scan.rosterRow (S.trace i).dag (S.trace i).log j s
  initial : ∀ i j u, (R i).initial j u = Scan.rosterLeaf (S.trace i).dag (S.trace i).log j u

def next (prev : Cells t q) (a : Fin t) (s : Wide.Slot q) : Tick Bool :=
  testSome t fun b ↦
    let r := R b
    let other := R a
    let used := testSome (q+1) fun j ↦ ⟨prev[b.val][j.val] && r.prior j s,7⟩
    let same := decide (r.group = other.group) &&
      sameLog (Feature.key m (r.word s)) (Feature.key m (other.word s))
    ⟨same && (r.target s || used.value),used.steps+compareCost B W+12⟩

theorem next_value (ok : Represents R S) (prev : Cells t q) (a : Fin t) (s : Wide.Slot q) :
    (next R prev a s).value = S.step prev a s := by
  simp only [next,testSome_value,ok.view,ok.group,ok.prior,ok.target,Labeling.step]

def nextPrice (q t B W : Nat) := testBound t (testBound (q+1) 7+compareCost B W+12)

theorem next_steps (prev : Cells t q) (a : Fin t) (s : Wide.Slot q) :
    (next R prev a s).steps ≤ nextPrice q t B W := by
  apply testSome_steps
  intro j
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add_right _ (compareCost B W)
  apply testSome_steps
  intro i
  exact le_rfl

def rounds : Nat → Tick (Cells t q)
  | 0 => ⟨Vector.replicate t (Vector.replicate (q+1) false),3*t+3*(q+1)+4⟩
  | d+1 =>
    let prev := rounds d
    let v := grid (next R prev.value)
    ⟨v.value,prev.steps+v.steps+3⟩

theorem rounds_value (ok : Represents R S) (d : Nat) :
    (rounds R d).value = S.table d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [rounds,grid_value,ih,next_value R ok,Labeling.table]

def roundPrice (q t B W d : Nat) :=
  (3*t+3*(q+1)+4) + d*(gridPrice t (q+1) (nextPrice q t B W)+3)

theorem rounds_steps (d : Nat) : (rounds R d).steps ≤ roundPrice q t B W d := by
  induction d with
  | zero => simp only [rounds,roundPrice,Nat.zero_mul,Nat.add_zero,le_refl]
  | succ d ih =>
    rw [roundPrice,Nat.succ_mul d,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add ih (grid_steps (next_steps R _))) 3

theorem rounds_poly {q t B W d : Nat → Nat}
    (pq : PolyBound q) (pt : PolyBound t) (pB : Short B) (pW : Short W) (pd : PolyBound d) :
    PolyBound (fun z ↦ roundPrice (q z) (t z) (B z) (W z) (d z)) :=
  let rows := pq.add (PolyBound.const 1)
  let same := (PolyBound.add pB pW).add (PolyBound.const 12)
  let cost := test_poly pt (((test_poly rows (PolyBound.const 7)).add same).add (PolyBound.const 12))
  let three := PolyBound.const 3
  let zero := ((three.mul pt).add (three.mul rows)).add (PolyBound.const 4)
  zero.add (pd.mul ((grid_poly pt rows cost).add three))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
