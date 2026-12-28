module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostBank

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling)
open Pack.Labeling (Site Limits Palette Buckets)
open Pack.Meter (Slicer)
open HeldOut (Trace)
open Cost (Tick ViewBound scanBound scan_poly)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (close close_value closeBound close_steps close_poly)
open Teach.Meter (Code Grouping)
open Lottery.AddressSampler (rank encode encode_value encode_steps)
open Pack.Labeling (coords mem_coords length_coords)
open Select.Meter.Log (every_value some_value)

open Neighborhood (symbol unpack radix)
open Pack.Labeling (coor encodeList)
open Cost (collect collect_steps collect_value)

variable {m q p R : Nat} {base : Site m q → Bool}

def change (a : Entry m q) (b : Bool) := if b then !a.high else a.low

namespace Program

variable (R : Nat) (D : Lookup base)

def exceptions (T : Sheet m q) : Tick (List (Coord m q)) :=
  let xs := Cost.collect (fun c ↦
    let a := T c
    let b := D.run a.site
    ⟨Option.guard (fun _ ↦ change a b.value) c,b.steps+10⟩) (coords m q)
  ⟨xs.value,xs.steps+6*width m q+1⟩

theorem exceptions_value (L : Limits m q) :
    (exceptions D (sheet L)).value = L.errors base := by
  rw [exceptions]
  simp only [Cost.collect_value,D.value,Limits.errors,← List.filterMap_eq_filter]
  rfl

def listCost (m q p : Nat) := scanBound (width m q) (p+10) + 6*width m q + 1

theorem exceptions_steps (cheap : D.Within p) (T : Sheet m q) :
    (exceptions D T).steps ≤ listCost m q p := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add_right _ (6*width m q)
  apply Cost.collect_steps (length_coords _ _).le
  exact fun _ _ ↦ Nat.add_le_add_right (cheap _) 10

theorem exceptions_length (T : Sheet m q) :
    (exceptions D T).value.length ≤ width m q := by
  simp only [exceptions,Cost.collect_value]
  exact (List.length_filterMap_le _ _).trans (length_coords _ _).le

def pack (xs : List (Coord m q)) : Tick (Fin (Neighborhood.size m q R)) :=
  let digits := Cost.Path.table (fun i : Fin R ↦
    ⟨(symbol m q).symm xs[i.val]?,3*xs.length+9⟩)
  ⟨finFunctionFinEquiv digits.value,digits.steps+10*R+3⟩

theorem pack_value (xs : List (Coord m q)) : (pack R xs).value = encodeList R xs := by
  simp only [pack,table_value,encodeList]
  rfl

def packCost (m q R : Nat) := fillBound R (3*width m q+9) + 10*R+3

theorem pack_steps {xs : List (Coord m q)} (len : xs.length ≤ width m q) :
    (pack R xs).steps ≤ packCost m q R := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (10*R)
  apply table_steps
  exact fun _ ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 3 len) 9

def sparse : Program (Palette.sparse R base) where
  group T :=
    let xs := exceptions D T
    let out := pack R xs.value
    ⟨out.value,xs.steps+out.steps+2⟩
  label i s :=
    let b := D.run s
    let flag := testSome R fun j ↦
      ⟨decide (unpack m q R i j = some (coor s)),15⟩
    ⟨if flag.value then !b.value else b.value,b.steps+flag.steps+4⟩
  group_value L := by simp only [pack_value,exceptions_value,Palette.sparse]
  label_value i s := by
    have eq : ((List.finRange R).any fun j ↦ decide (unpack m q R i j = some (coor s))) =
        decide (coor s ∈ Neighborhood.changes m q R i) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq,
        Neighborhood.changes,Finset.mem_filter,Finset.mem_univ]
    simp only [testSome_value,D.value,eq,Palette.sparse,Limits.edit]

def sparseCost (m q p R : Nat) :=
  listCost m q p + packCost m q R + 2 + (p + testBound R 15 + 4)

theorem sparse_within (cheap : D.Within p) :
    (sparse R D).Within (sparseCost m q p R) := by
  constructor
  · intro T
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.add_le_add_right (Nat.add_le_add (exceptions_steps D cheap T)
      (pack_steps R (exceptions_length D T))) 2
  intro i s
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (cheap s)
  apply testSome_steps
  exact fun _ ↦ le_rfl

theorem sparse_poly {m q p R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pr : PolyBound R) :
    PolyBound (fun z ↦ sparseCost (m z) (q z) (p z) (R z)) :=
  let w := width_poly pm pq
  let xs := ((scan_poly w (pp.add (PolyBound.const 10))).add
    ((PolyBound.const 6).mul w)).add (PolyBound.const 1)
  let digit := ((PolyBound.const 3).mul w).add (PolyBound.const 9)
  let digits := ((fill_poly pr digit).add ((PolyBound.const 10).mul pr)).add (PolyBound.const 3)
  ((xs.add digits).add (PolyBound.const 2)).add
    ((pp.add (test_poly pr (PolyBound.const 15))).add (PolyBound.const 4))

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
