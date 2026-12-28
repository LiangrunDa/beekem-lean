module

public import Proofs.BeeKEM.Security.PhaseCostBatchCheck
public import Proofs.BeeKEM.Security.PhaseCostBatchFamily
public import Proofs.BeeKEM.Security.PhaseLearningGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy.Meter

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
open Joint (Pair combine)
open Pack (Feature Labeling)
open Pack.Labeling (Cache)
open Teach.Closure.Meter (Store Represents precompute precompute_steps prePrice indexPrice index_poly
  compile_value compile_steps lookup_value lookup_steps readPrice read_poly)
open Joint.Meter (Sized filterBoth filterBoth_value filterBoth_steps filterBoth_log filter_poly
  filterCost PairCode)

open Select.Meter (first first_value first_steps)
open Cost (scanBound scan_poly)
open BatchFit.Meter (labels check check_eq check_steps checkPrice check_poly)
open Teach.Closure.Meter (roundPrice gridPrice nextPrice startPrice wordsPrice)

variable {m q B W t n p : Nat} {F : Feature m q W} (D : Feature.Program F)
    (pos : 0 < B) (k : Nat)

def prepend (a : Fin B) (L : Vector (Fin B) n) : Tick (Vector (Fin B) (n+1)) :=
  ⟨Vector.ofFn (Fin.cons a (labels L)),8*(n+1)+3⟩

theorem labels_ofFn (c : Fin n → Fin B) : labels (Vector.ofFn c) = c := by
  funext i
  simp [labels]

theorem prepend_value (a : Fin B) (c : Fin n → Fin B) :
    (prepend a (Vector.ofFn c)).value = Vector.ofFn (Fin.cons a c) := by
  simp only [prepend,labels_ofFn]

def attempt (Y : Fin (n+1) → Trace m) (L : Vector (Fin B) n) (a : Fin B) : Tick Bool :=
  let c := prepend a L
  let out := BatchFit.Meter.check D k Y c.value
  ⟨out.value,c.steps+out.steps+3⟩

theorem attempt_value (Y : Fin (n+1) → Trace m) (c : Fin n → Fin B) (a : Fin B) :
    (attempt D k Y (Vector.ofFn c) a).value = Greedy.test F k Y c a := by
  simp only [attempt,prepend_value,BatchFit.Meter.check_eq,Greedy.test]

def choose (Y : Fin (n+1) → Trace m) (L : Vector (Fin B) n) : Tick (Fin B) :=
  let out := Select.Meter.first (attempt D k Y L) (List.finRange B)
  ⟨out.value.getD ⟨0,pos⟩,out.steps+3*B+5⟩

theorem choose_value (Y : Fin (n+1) → Trace m) (c : Fin n → Fin B) :
    (choose D pos k Y (Vector.ofFn c)).value = Greedy.pick F pos k Y c := by
  simp only [choose,first_value,attempt_value,Greedy.pick]

def rest (Y : Fin (n+1) → Trace m) : Tick (Fin n → Trace m) :=
  Cost.Path.table fun i ↦ ⟨Y i.succ,3⟩

theorem rest_value (Y : Fin (n+1) → Trace m) : (rest Y).value = Y ∘ Fin.succ := by
  simp only [rest,table_value,Function.comp_def]

def run : (n : Nat) → (Fin n → Trace m) → Tick (Vector (Fin B) n)
  | 0,_ => ⟨Vector.ofFn Fin.elim0,1⟩
  | n+1,Y =>
    let ys := rest Y
    let done := run n ys.value
    let hit := choose D pos k Y done.value
    let result := prepend hit.value done.value
    ⟨result.value,done.steps+ys.steps+hit.steps+result.steps+5⟩

theorem run_value (n : Nat) (Y : Fin n → Trace m) :
    (run D pos k n Y).value = Vector.ofFn (Greedy.label F pos k n Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,rest_value,ih,choose_value,prepend_value,Greedy.label]

theorem check_mono (m q B W p : Nat) (le : n ≤ t) :
    checkPrice m q n B W p ≤ checkPrice m q t B W p := by
  unfold checkPrice BatchFit.Meter.trainCost indexPrice Teach.Closure.Meter.price
    roundPrice gridPrice nextPrice startPrice wordsPrice BatchFit.Meter.inspectPrice
    BatchFit.Meter.selectPrice readPrice fillBound testBound scanBound
  gcongr

def chooseCost (m q t B W p : Nat) :=
  scanBound B (8*t+3+checkPrice m q t B W p+3)+3*B+5

theorem choose_steps (Y : Fin (n+1) → Trace m) (L : Vector (Fin B) n)
    (fast : D.Within p) (len : TraceCode.Sized q Y) (le : n+1 ≤ t) :
    (choose D pos k Y L).steps ≤ chooseCost m q t B W p := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (3*B)
  apply first_steps List.length_finRange.le
  intro a _
  apply Nat.add_le_add_right _ 3
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) 3)
    ((BatchFit.Meter.check_steps D k Y _ fast len).trans (check_mono m q B W p le))

def stageCost (m q t B W p : Nat) :=
  fillBound t 3+chooseCost m q t B W p+(8*t+3)+5

theorem run_steps (n : Nat) (Y : Fin n → Trace m)
    (fast : D.Within p) (len : TraceCode.Sized q Y) (le : n ≤ t) :
    (run D pos k n Y).steps ≤ 1+n*stageCost m q t B W p := by
  induction n with
  | zero => simp only [run,Nat.zero_mul,Nat.add_zero,le_refl]
  | succ n ih =>
    have restLen : TraceCode.Sized q (rest Y).value := by
      rw [rest_value]
      exact fun i ↦ len i.succ
    have paid := ih _ restLen (by omega)
    have saved : (rest Y).steps ≤ fillBound t 3 := by
      refine le_trans (b := fillBound n 3) ?_ ?_
      · apply table_steps
        exact fun _ ↦ le_rfl
      unfold fillBound
      gcongr
      omega
    rw [Nat.succ_mul n,← Nat.add_assoc]
    unfold stageCost
    rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    apply Nat.add_le_add_right _ 5
    apply Nat.add_le_add _ (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) 3)
    rw [← Nat.add_assoc]
    apply Nat.add_le_add _ (choose_steps D pos k Y _ fast len le)
    exact Nat.add_le_add paid saved

def algorithm : BatchFit.Meter.Code (Greedy.plan F pos) where
  field := D
  label k n Y := run D pos k n Y
  correct k n Y := run_value D pos k n Y

def bound (m q t B W p : Nat) := p+(1+t*stageCost m q t B W p)

theorem algorithm_within (t : Nat) (fast : D.Within p) :
    (algorithm D pos).Within k t (bound m q t B W p) where
  field s xs l v := (fast s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (run_steps D pos k t Y fast len le_rfl).trans (Nat.le_add_left _ _)

theorem bound_poly {m q t B W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound (m z) (q z) (t z) (B z) (W z) (p z)) :=
  let three := PolyBound.const 3
  let five := PolyBound.const 5
  let array := ((PolyBound.const 8).mul pt).add three
  let one := (array.add (BatchFit.Meter.check_poly pm pq pt pB pW pp)).add three
  let search := ((scan_poly pB one).add (three.mul pB)).add five
  let step := (((fill_poly pt three).add search).add array).add five
  pp.add ((PolyBound.const 1).add (pt.mul step))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy.Meter
