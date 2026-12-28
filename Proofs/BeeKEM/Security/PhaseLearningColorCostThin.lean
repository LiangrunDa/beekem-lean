module

public import Proofs.BeeKEM.Security.PhaseLearningColorThin
public import Proofs.BeeKEM.Security.PhaseLearningColorCostBucket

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

open Pack.Labeling

variable {m q d p u : Nat}

namespace ID

variable (R : Nat) (flag : Fin d → Tick Bool)

def collect : Tick (List (Fin d)) :=
  let xs := Cost.collect (fun i ↦
    let b := flag i
    ⟨Option.guard (fun _ ↦ b.value) i,b.steps+3⟩) (List.finRange d)
  ⟨xs.value,xs.steps+3*d+1⟩

theorem collect_value : (collect flag).value = Thin.ids (fun i ↦ (flag i).value) := by
  simp only [collect,Cost.collect_value,Thin.ids,← List.filterMap_eq_filter]
  rfl

theorem collect_length : (collect flag).value.length ≤ d := by
  rw [collect_value,Thin.ids]
  exact (List.length_filter_le _ _).trans List.length_finRange.le

def run : Tick (Fin ((d+1)^R)) :=
  let xs := collect flag
  let digits := Cost.Path.table (fun i : Fin R ↦
    ⟨(finSuccEquiv d).symm xs.value[i.val]?,3*xs.value.length+9⟩)
  ⟨finFunctionFinEquiv digits.value,xs.steps+digits.steps+10*R+3⟩

theorem run_value : (run R flag).value =
    Thin.write R (Thin.ids (fun i ↦ (flag i).value)) := by
  simp only [run,collect_value,table_value,Thin.write]

def cost (d p R : Nat) :=
  scanBound d (p+3) + 3*d + 1 + fillBound R (3*d+9) + 10*R + 3

theorem run_steps (cheap : ∀ i, (flag i).steps ≤ p) :
    (run R flag).steps ≤ cost d p R := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (10*R)
  apply Nat.add_le_add
  · apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add_right _ (3*d)
    apply Cost.collect_steps (List.length_finRange (n := d)).le
    exact fun i _ ↦ Nat.add_le_add_right (cheap i) 3
  apply table_steps
  exact fun _ ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 3 (collect_length flag)) 9

theorem poly {d p R : Nat → Nat} (pd : PolyBound d) (pp : PolyBound p) (pr : PolyBound R) :
    PolyBound (fun z ↦ cost (d z) (p z) (R z)) :=
  let w := (PolyBound.const 3).mul pd
  let xs := ((scan_poly pd (pp.add (PolyBound.const 3))).add w).add (PolyBound.const 1)
  let digits := fill_poly pr (w.add (PolyBound.const 9))
  ((xs.add digits).add ((PolyBound.const 10).mul pr)).add (PolyBound.const 3)

end ID

namespace Program

variable {D : Buckets m q d} (base : Lookup D.base) (bit : Lookup D.bit) (R : Nat)

theorem flag_value (i : Fin ((d+1)^R)) (k : Option (Fin d)) :
    ((List.finRange R).any fun j ↦ k.isSome && decide (Thin.unpack i j = k)) =
      (k.map (Thin.test i)).getD false := by
  cases k <;> simp [Thin.test]

def thin : Program (D.thin R) where
  group T := ID.run R (mark base bit T)
  label i s :=
    let b := base.run s
    let a := bit.run s
    let flag := testSome R fun j ↦
      ⟨a.value.isSome && decide (Thin.unpack i j = a.value),15⟩
    ⟨if flag.value then !b.value else b.value,b.steps+a.steps+flag.steps+6⟩
  group_value L := by simp only [ID.run_value,mark_value,Buckets.thin]
  label_value i s := by
    simp only [testSome_value,base.value,bit.value,Buckets.thin,Limits.edit,Buckets.read]
    rw [flag_value]
    rfl

def thinCost (m q d p u R : Nat) :=
  ID.cost d (markCost m q p u) R + (p+u+testBound R 15+6)

theorem thin_within (a : base.Within p) (b : bit.Within u) :
    (thin base bit R).Within (thinCost m q d p u R) := by
  constructor
  · intro T
    exact (ID.run_steps R _ (mark_steps base bit a b T)).trans (Nat.le_add_right _ _)
  intro i s
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (Nat.add_le_add (a _) (b _))
  apply testSome_steps
  exact fun _ ↦ le_rfl

theorem thin_poly {m q d p u R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pd : PolyBound d) (pp : PolyBound p) (pu : PolyBound u) (pr : PolyBound R) :
    PolyBound (fun z ↦ thinCost (m z) (q z) (d z) (p z) (u z) (R z)) :=
  let w := width_poly pm pq
  let step := ((scan_poly w ((pp.add pu).add (PolyBound.const 14))).add
    ((PolyBound.const 6).mul w)).add (PolyBound.const 1)
  (ID.poly pd step pr).add
    (((pp.add pu).add (test_poly pr (PolyBound.const 15))).add (PolyBound.const 6))

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
