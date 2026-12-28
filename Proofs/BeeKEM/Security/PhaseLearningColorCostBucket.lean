module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostSparse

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

variable {m q d p u : Nat}

namespace Program

variable {D : Buckets m q d} (base : Lookup D.base) (bit : Lookup D.bit)

def mark (T : Sheet m q) (i : Fin d) : Tick Bool :=
  let flag := Cost.someOf (coords m q) fun c ↦
    let a := T c
    let b := base.run a.site
    let j := bit.run a.site
    ⟨change a b.value && decide (j.value = some i),b.steps+j.steps+14⟩
  ⟨flag.value,flag.steps+6*width m q+1⟩

theorem mark_value (L : Limits m q) (i : Fin d) :
    (mark base bit (sheet L) i).value = D.marked L i := by
  simp only [mark,some_value,base.value,bit.value]
  rfl

def markCost (m q p u : Nat) := scanBound (width m q) (p+u+14) + 6*width m q+1

theorem mark_steps (a : base.Within p) (b : bit.Within u) (T : Sheet m q) (i : Fin d) :
    (mark base bit T i).steps ≤ markCost m q p u := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add_right _ (6*width m q)
  apply Cost.someOf_steps (length_coords _ _).le
  exact fun c _ ↦ Nat.add_le_add_right (Nat.add_le_add (a _) (b _)) 14

def buckets : Program D.palette where
  group T :=
    let bits := Cost.Path.table (mark base bit T)
    let i := encode bits.value
    ⟨i.value,bits.steps+i.steps+3⟩
  label i s :=
    let b := base.run s
    let key := bit.run s
    let flag := (key.value.map ((rank d).symm i)).getD false
    ⟨if flag then !b.value else b.value,b.steps+key.steps+15⟩
  group_value L := by simp only [table_value,mark_value,encode_value,Buckets.palette]
  label_value _ _ := by simp only [base.value,bit.value,Buckets.palette,Limits.edit,Buckets.read]; rfl

def bucketCost (m q p u d : Nat) :=
  fillBound d (markCost m q p u) + (8*d+2) + 3 + (p+u+15)

theorem buckets_within (a : base.Within p) (b : bit.Within u) :
    (buckets base bit).Within (bucketCost m q p u d) := by
  constructor
  · intro T
    simp only [buckets,encode_steps]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.add_le_add_right _ 3
    apply Nat.add_le_add_right _ (8*d+2)
    exact table_steps (mark_steps base bit a b T)
  intro i s
  exact (Nat.add_le_add_right (Nat.add_le_add (a s) (b s)) 15).trans (Nat.le_add_left _ _)

theorem bucket_poly {m q p u d : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pu : PolyBound u) (pd : PolyBound d) :
    PolyBound (fun z ↦ bucketCost (m z) (q z) (p z) (u z) (d z)) :=
  let w := width_poly pm pq
  let step := ((scan_poly w ((pp.add pu).add (PolyBound.const 14))).add
    ((PolyBound.const 6).mul w)).add (PolyBound.const 1)
  let out := ((PolyBound.const 8).mul pd).add (PolyBound.const 2)
  (((fill_poly pd step).add out).add (PolyBound.const 3)).add
    ((pp.add pu).add (PolyBound.const 15))

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
