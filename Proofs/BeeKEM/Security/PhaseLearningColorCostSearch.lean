module

public import Proofs.BeeKEM.Security.PhaseLearningColorAny
public import Proofs.BeeKEM.Security.PhaseLearningColorCostFamily
public import Proofs.BeeKEM.Security.CommonCostMenu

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

open Compile (Source unrestricted AccessCode)
variable {m q B W k p u : Nat} {F : Feature m q W} {P : Palette m q B}

namespace Program

variable (U : Program P) (pos : 0 < B) (D : Feature.Program F)
    (k : Nat) (v : Trace m)

def read (i : Fin B) (c : Coord m q) : Tick Bool :=
  let s := atSite D v c
  let mark := U.label i s.value
  ⟨mark.value,s.steps+mark.steps+2⟩

theorem read_value (i : Fin B) (c : Coord m q) :
    (U.read D v i c).value = P.label i ((limits F k v).atSite c) := by
  simp only [read,atSite_value D k v,U.label_value]

theorem read_steps (cheap : U.Within u) (short : D.Within p)
    (len : v.log.length ≤ q+1) (views : ViewBound v.log (q+1)) (i : Fin B) (c : Coord m q) :
    (U.read D v i c).steps ≤ Slicer.price q + p + 5 + u + 2 :=
  Nat.add_le_add_right (Nat.add_le_add (atSite_steps D v short len views c)
    (cheap.label _ _)) 2

def source : Source ((limits F k v).menu pos P.label) :=
  Source.byBits (fun i x ↦ U.read D v i (.inl x)) (fun i j ↦ U.read D v i (.inr j))
    (fun i x ↦ U.read_value D k v i (.inl x)) (fun i j ↦ U.read_value D k v i (.inr j))

theorem source_within (cheap : U.Within u) (short : D.Within p)
    (len : v.log.length ≤ q+1) (views : ViewBound v.log (q+1)) :
    (U.source pos D k v).Within (Source.cache m q (Slicer.price q + p + 5 + u + 2)) :=
  Source.byBits_within _ _ _ _ (fun i x ↦ U.read_steps D v cheap short len views i (.inl x))
    (fun i j ↦ U.read_steps D v cheap short len views i (.inr j))

def search : Code (classify (Palette.lookup pos P.label) pos F k) where
  field := D
  keep _ := ⟨true,1⟩
  group tr :=
    let r := (U.source pos D k tr).seek (unrestricted m) k tr
    ⟨r.value.getD ⟨0,pos⟩,r.steps+4⟩
  keep_value _ := rfl
  group_value tr := by simp only [Source.seek_value]; rfl

def searchCost (m q B p u : Nat) :=
  Source.price m q B (Source.cache m q (Slicer.price q + p + 5 + u + 2)) 1 + p + 1

theorem search_within (cheap : U.Within u) (short : D.Within p) :
    (U.search pos D k).Within (searchCost m q B p u) := by
  constructor
  · exact fun j xs len views ↦ (short j xs len views).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 1))
  · exact fun _ _ _ ↦ Nat.le_add_left _ _
  intro tr len views
  exact ((U.source pos D k tr).seek_steps (unrestricted m) k tr
    (U.source_within pos D k tr cheap short len views) AccessCode.unrestricted_within len views).trans
      ((Nat.le_add_right _ p).trans (Nat.le_add_right _ 1))

theorem search_poly {m q B p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ searchCost (m z) (q z) (B z) (p z) (u z)) :=
  let cell := ((((Slicer.price_poly pq).add pp).add (PolyBound.const 5)).add pu).add
    (PolyBound.const 2)
  ((Source.price_poly pm pq pb (Source.cache_poly pm pq cell) (PolyBound.const 1)).add pp).add
    (PolyBound.const 1)

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
