module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostPalette
public import Proofs.BeeKEM.Security.SelectCostLookup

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

open Select.Meter (first first_value first_steps)

variable {m q B p u : Nat}

namespace Program

variable {bank : Fin p → Palette m q B} (pos : 0 < p)
    (U : ∀ i, Program (bank i))

def join : Program (Palette.join pos bank) where
  group T :=
    let a := Cost.Path.table fun i ↦ (U i).assess T
    let r := Select.Meter.first (fun j ↦ ⟨(a.value j).2,4⟩) (List.finRange p)
    let i := r.value.getD ⟨0,pos⟩
    ⟨finProdFinEquiv (i,(a.value i).1),a.steps+r.steps+3*p+12⟩
  label j s :=
    let r := finProdFinEquiv.symm j
    let t := (U r.1).label r.2 s
    ⟨t.value,t.steps+7⟩
  group_value L := by
    simp only [table_value,assess_value,first_value,Palette.join,Palette.firstFit]
  label_value _ _ := by simp only [label_value,Palette.join]

def joinCost (m q p u : Nat) :=
  fillBound p (assessCost m q u) + scanBound p 4 + 3*p + 12 + u

theorem join_within (cheap : ∀ i, (U i).Within u) :
    (join pos U).Within (joinCost m q p u) := by
  constructor
  · intro T
    apply le_trans _ (Nat.le_add_right _ u)
    apply Nat.add_le_add_right _ 12
    apply Nat.add_le_add_right _ (3*p)
    apply Nat.add_le_add
    · apply table_steps
      exact fun i ↦ (U i).assess_steps (cheap i) T
    apply first_steps (List.length_finRange (n := p)).le
    exact fun _ _ ↦ le_rfl
  intro j s
  apply le_trans (Nat.add_le_add_right ((cheap _).label _ _) 7)
  unfold joinCost
  omega

theorem join_poly {m q p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ joinCost (m z) (q z) (p z) (u z)) :=
  ((((fill_poly pp (assess_poly pm pq pu)).add (scan_poly pp (PolyBound.const 4))).add
    ((PolyBound.const 3).mul pp)).add (PolyBound.const 12)).add pu

end Program

structure Lookup {α : Type} (f : Site m q → α) where
  run : Site m q → Tick α
  value : ∀ s, (run s).value = f s

namespace Lookup

variable {α : Type} {f : Site m q → α}

def Within (D : Lookup f) (u : Nat) := ∀ s, (D.run s).steps ≤ u

def const (a : α) : Lookup (m := m) (q := q) (fun _ ↦ a) :=
  ⟨fun _ ↦ ⟨a,1⟩,fun _ ↦ rfl⟩

theorem const_within (a : α) : (const (m := m) (q := q) a).Within 1 :=
  fun _ ↦ le_rfl

def byIndex (v : Vector α (width m q)) :=
  fun s : Site m q ↦ v[(finSumFinEquiv (Labeling.coor s)).val]

def vector (v : Vector α (width m q)) : Lookup (byIndex (m := m) (q := q) v) :=
  ⟨fun s ↦ ⟨byIndex v s,7⟩,fun _ ↦ rfl⟩

theorem vector_within (v : Vector α (width m q)) : (vector (m := m) (q := q) v).Within 7 :=
  fun _ ↦ le_rfl

end Lookup

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
