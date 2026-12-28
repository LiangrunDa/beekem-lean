module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactLayout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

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
open Cost (Tick every every_steps every_true scanBound scan_poly)
open Cost.Path (table_value table_steps)
open Learning.Meter (TraceCode close_poly)
open Select.Meter.Log (extract_poly testSome testSome_value testSome_steps testBound test_poly
  fillBound fill_poly)
open Lottery.Audit (wallet_poly)
open VCD.Meter (flag cache cache_value cache_steps)
open Filtered.Meter (mark mark_steps mark_value checkCost)
open Joint.Meter
open Panel.Meter (field)
open Pack.Labeling (coords)

variable {m q n C : Nat}

def find (s : Rounds (Color.Sheet m q) n) : Tick (Coord m q → Bool) :=
  let T := Cost.Path.table fun i : Fin (Color.width m q) ↦
    let c := finSumFinEquiv.symm i
    testSome n fun j ↦
      ⟨Prune.Meter.conflict 1 ((s j).1 c) ((s j).2 c),2*Nat.clog 2 1+52⟩
  ⟨fun c ↦ T.value (finSumFinEquiv c),T.steps+4⟩

def same (H : Coord m q → Bool) (b : Bool) (s t : Color.Sheet m q) : Tick Bool :=
  let r := every (coords m q) fun c ↦
    ⟨!H c || (flag b (s c) == flag b (t c)),29⟩
  ⟨r.value,r.steps + 5*Color.width m q+4⟩

def compare (H : Coord m q → Bool) (s t : Color.Sheet m q) : Tick Bool :=
  let a := same H false s t
  let b := same H true s t
  ⟨a.value || b.value,a.steps+b.steps+12⟩

def verify (q k n C : Nat) (v : Fin (total n C) → Trace m) : Tick Bool :=
  let T := cache (field m q) k v
  let u := layout (Color.Sheet m q) n C T.value
  let H := find u.1
  let comp := testSome C fun i ↦ compare H.value u.2.1 (u.2.2 i)
  let valid := mark q k (v (center n C))
  ⟨!valid.value.1 || !comp.value,T.steps+H.steps+comp.steps+valid.steps+25⟩

theorem same_value (k : Nat) (H : Coord m q → Bool) (b : Bool) (x y : Trace m) :
    (same H b (Color.sheet (Joint.limits (observation m q) k x))
      (Color.sheet (Joint.limits (observation m q) k y))).value = equal H k b x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [same,every_true,equal,List.all_eq_true]
  rfl

theorem verify_value (q k n C : Nat) (v : Fin (total n C) → Trace m) :
    (verify q k n C v).value = report q k n C v := by
  let u := layout (Trace m) n C v
  have hf : (find (layout (Color.Sheet m q) n C (cache (field m q) k v).value).1).value =
      scan q k u.1 := by
    funext c
    simp only [find,table_value,testSome_value,Equiv.symm_apply_apply,cache_value,scan]
    rfl
  simp only [verify,hf,mark_value,testSome_value,report]
  simp only [cache_value]
  congr 3
  funext i
  exact congrArg₂ (· || ·) (same_value k (scan q k u.1) false u.2.1 (u.2.2 i))
    (same_value k (scan q k u.1) true u.2.1 (u.2.2 i))

def searchCost (m q n : Nat) :=
  fillBound (Color.width m q) (testBound n (2*Nat.clog 2 1+52))+4

def sameCost (m q : Nat) := scanBound (Color.width m q) 29 + 5*Color.width m q + 4

def price (m q n C : Nat) :=
  fillBound (total n C) (Color.loadCost m q 1) + searchCost m q n +
    testBound C (sameCost m q+sameCost m q+12) + checkCost m q + 25

theorem find_steps (s : Rounds (Color.Sheet m q) n) :
    (find s).steps ≤ searchCost m q n := by
  apply Nat.add_le_add_right _ 4
  exact table_steps fun _ ↦ testSome_steps fun _ ↦ le_rfl

theorem same_steps (H : Coord m q → Bool) (b : Bool) (s t : Color.Sheet m q) :
    (same H b s t).steps ≤ sameCost m q := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ _
  exact every_steps (Pack.Labeling.length_coords m q).le (fun _ _ ↦ le_rfl)

theorem verify_steps (q k n C : Nat) (v : Fin (total n C) → Trace m)
    (lim : TraceCode.Sized q v) :
    (verify q k n C v).steps ≤ price m q n C := by
  apply Nat.add_le_add_right _ 25
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (cache_steps (field m q) k v (fun _ _ _ _ ↦ le_rfl) lim)
    (find_steps _)) ?_) (mark_steps q k _ (lim _).1 (lim _).2)
  apply testSome_steps
  intro i
  exact Nat.add_le_add_right (Nat.add_le_add (same_steps _ _ _ _) (same_steps _ _ _ _)) _

theorem total_poly {n C : Nat → Nat} (pn : PolyBound n) (pC : PolyBound C) :
    PolyBound (fun z ↦ total (n z) (C z)) := (pn.add pn).add (pC.add (PolyBound.const 1))

theorem price_poly {m q n C : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pC : PolyBound C) :
    PolyBound (fun z ↦ price (m z) (q z) (n z) (C z)) :=
  let w := Color.width_poly pm pq
  let pair := ((scan_poly w (PolyBound.const 29)).add
    ((PolyBound.const 5).mul w)).add (PolyBound.const 4)
  let scan := (fill_poly w (test_poly pn (PolyBound.const (2*Nat.clog 2 1+52)))).add
    (PolyBound.const 4)
  let cmp := test_poly pC ((pair.add pair).add (PolyBound.const 12))
  let lim := pq.add (PolyBound.const 1)
  let ok := (((close_poly pm pq lim).add (extract_poly lim)).add
    (wallet_poly pq lim)).add (PolyBound.const 6)
  let cached := fill_poly (total_poly pn pC) (Color.load_poly pm pq (PolyBound.const 1))
  ((((cached.add scan).add cmp).add ok).add (PolyBound.const 25))

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
