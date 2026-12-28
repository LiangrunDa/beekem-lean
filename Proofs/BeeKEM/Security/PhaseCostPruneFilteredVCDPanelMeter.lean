module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

namespace Meter

open Neighborhood (Coord)
open Cost (Tick every every_steps every_true someOf someOf_true someOf_steps scanBound scan_poly)
open Learning.Meter (TraceCode close_poly)
open Select.Meter.Log (extract_poly test_poly fillBound fill_poly)
open Lottery.Audit (wallet_poly)
open VCD.Meter (Cache cache cache_steps locate locate_steps locate_value locateCost matchAt
  matchAt_value matchCost matchAt_steps)
open Filtered.Meter (mark mark_steps mark_value checkCost)
open Joint.Meter

variable {m q n B p : Nat}

def scan (hit : Fin n → Fin n → Tick Bool) : List (Fin n) → Tick (List (Fin n))
  | [] => ⟨[],1⟩
  | i::is =>
    let tail := scan hit is
    let found := someOf tail.value (hit i)
    ⟨if found.value then tail.value else i :: tail.value,tail.steps+found.steps+4⟩

theorem scan_value (hit : Fin n → Fin n → Tick Bool) (xs : List (Fin n)) :
    (scan hit xs).value = sweep (fun i j ↦ (hit i j).value) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [scan,sweep,ih,someOf_true,List.any_eq_true]

theorem scan_steps {hit : Fin n → Fin n → Tick Bool}
    (small : ∀ i j, (hit i j).steps ≤ p) (xs : List (Fin n)) (len : xs.length ≤ n) :
    (scan hit xs).steps ≤ 1+xs.length*(scanBound n p+4) := by
  induction xs with
  | nil => simp [scan]
  | cons i is ih =>
    rw [List.length_cons] at len
    have bound := ih (by omega)
    have tail : (scan hit is).value.length ≤ n := by
      rw [scan_value]
      exact (shorter _ _).trans (by omega)
    have fee := someOf_steps tail (fun j _ ↦ small i j)
    simp only [scan,List.length_cons,Nat.succ_mul]
    omega

def test (T : Cache m q n) (H : Coord m q → Bool) (i j : Fin n) : Tick Bool :=
  let left := matchAt T false H i j
  let right := matchAt T true H i j
  ⟨left.value || right.value,left.steps+right.steps+2⟩

def field (m q : Nat) : Feature.Program (observation m q) :=
  ⟨fun _ _ ↦ ⟨0,1⟩,fun _ _ ↦ rfl⟩

def verify (q k B : Nat) (Y : Fin n → Trace m) : Tick Bool :=
  let T := cache (field m q) k Y
  let H := locate 1 T.value (fun _ ↦ true)
  let V := scan (test T.value H.value) (List.finRange n)
  let G := every (List.finRange n) fun i ↦
    let s := mark q k (Y i)
    ⟨s.value.1,s.steps+1⟩
  ⟨G.value && decide (V.value.length ≤ B),T.steps+H.steps+V.steps+G.steps+10*n+B+9⟩

theorem verify_value (q k B : Nat) (Y : Fin n → Trace m) :
    (verify q k B Y).value = pass q k B Y := by
  apply Bool.eq_iff_iff.mpr
  simp only [verify,scan_value,test,locate_value,matchAt_value,every_true,mark_value,
    Bool.and_eq_true,pass,List.all_eq_true]
  rfl

def price (m q n B : Nat) :=
  fillBound n (Color.loadCost m q 1) + locateCost m q 1 n +
    (1+n*(scanBound n (matchCost m q + matchCost m q + 2)+4)) +
      scanBound n (checkCost m q+1)+10*n+B+9

theorem verify_steps (q k B : Nat) (Y : Fin n → Trace m) (len : TraceCode.Sized q Y) :
    (verify q k B Y).steps ≤ price m q n B := by
  let T := (cache (field m q) k Y).value
  let H := (locate 1 T (fun _ ↦ true)).value
  have bound (i j : Fin n) :
      (test T H i j).steps ≤ matchCost m q + matchCost m q + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (matchAt_steps T false H i j)
      (matchAt_steps T true H i j)) 2
  have counted := scan_steps bound (List.finRange n) List.length_finRange.le
  rw [List.length_finRange] at counted
  apply Nat.add_le_add_right _ 9
  apply Nat.add_le_add_right _ B
  apply Nat.add_le_add_right _ (10*n)
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (cache_steps (field m q) k Y (fun _ _ _ _ ↦ le_rfl) len)
    (locate_steps _ 1 T)) counted) ?_
  apply every_steps List.length_finRange.le
  intro i _
  exact Nat.add_le_add_right (mark_steps q k (Y i) (len i).1 (len i).2) 1

theorem price_poly {m q n B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pB : PolyBound B) :
    PolyBound (fun z ↦ price (m z) (q z) (n z) (B z)) :=
  let w := Color.width_poly pm pq
  let pair := ((scan_poly w (PolyBound.const 24)).add
    ((PolyBound.const 5).mul w)).add (PolyBound.const 3)
  let fieldCost := (fill_poly w (test_poly pn (test_poly pn
    (((PolyBound.const 2).mul (PolyBound.const 1).clog_two).add
      (PolyBound.const 41))))).add (PolyBound.const 3)
  let sweepCost := (PolyBound.const 1).add (pn.mul
    ((scan_poly pn ((pair.add pair).add (PolyBound.const 2))).add (PolyBound.const 4)))
  let lim := pq.add (PolyBound.const 1)
  let ok := (((close_poly pm pq lim).add (extract_poly lim)).add
    (wallet_poly pq lim)).add (PolyBound.const 6)
  let admission := scan_poly pn (ok.add (PolyBound.const 1))
  let cached := fill_poly pn (Color.load_poly pm pq (PolyBound.const 1))
  ((((((cached.add fieldCost).add sweepCost).add admission).add
    ((PolyBound.const 10).mul pn)).add pB).add (PolyBound.const 9))

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
