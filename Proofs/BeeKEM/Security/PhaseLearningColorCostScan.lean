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

namespace Program

variable {m q B u : Nat} {r : Site m q → Bool}
    {rules : Fin B → Site m q → Bool}

def fixed (D : Lookup r) : Program (Palette.fixed r) where
  group _ := ⟨0,1⟩
  label _ := D.run
  group_value _ := rfl
  label_value _ := D.value

theorem fixed_within (D : Lookup r) (cheap : D.Within u) :
    (fixed D).Within (u+1) :=
  ⟨fun _ ↦ Nat.le_add_left _ _, fun _ s ↦ (cheap s).trans (Nat.le_add_right _ _)⟩

variable (pos : 0 < B) (D : ∀ i, Lookup (rules i))

def scan : Program (Palette.scan pos rules) where
  group T :=
    let out := (join (bank := Palette.fixed ∘ rules) pos (fun i ↦ fixed (D i))).group T
    ⟨(finProdFinEquiv.symm out.value).1,out.steps+6⟩
  label i := (D i).run
  group_value _ := by simp only [group_value,Palette.join,Equiv.symm_apply_apply,Palette.scan]
  label_value i := (D i).value

def scanCost (m q B u : Nat) := joinCost m q B (u+1)+6

theorem scan_within (cheap : ∀ i, (D i).Within u) :
    (scan pos D).Within (scanCost m q B u) := by
  constructor
  · intro T
    exact Nat.add_le_add_right ((join_within (bank := Palette.fixed ∘ rules) pos _
      (fun i ↦ fixed_within (D i) (cheap i))).group T) 6
  intro i s
  apply (cheap i s).trans
  unfold scanCost joinCost
  omega

theorem scan_poly {m q B u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pu : PolyBound u) :
    PolyBound (fun z ↦ scanCost (m z) (q z) (B z) (u z)) :=
  (join_poly pm pq pb (pu.add (PolyBound.const 1))).add (PolyBound.const 6)

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
