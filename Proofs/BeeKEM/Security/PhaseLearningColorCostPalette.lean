module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostSheet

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

variable {m q B W p u : Nat} {F : Feature m q W} {P : Palette m q B}

structure Program (P : Palette m q B) where
  group : Sheet m q → Tick (Fin B)
  label : Fin B → Site m q → Tick Bool
  group_value : ∀ L, (group (sheet L)).value = P.group L
  label_value : ∀ i s, (label i s).value = P.label i s

namespace Program

variable (U : Program P)

structure Within (p : Nat) : Prop where
  group : ∀ T, (U.group T).steps ≤ p
  label : ∀ i s, (U.label i s).steps ≤ p

def assess (T : Sheet m q) : Tick (Fin B × Bool) :=
  let i := U.group T
  let pass := Cost.every (coords m q) fun c ↦
    let a := T c
    let b := U.label i.value a.site
    ⟨decide (a.low = true → b.value = true) && decide (b.value = true → a.high = true),
      b.steps + 12⟩
  ⟨(i.value,pass.value),i.steps+pass.steps+6*width m q+4⟩

theorem assess_value (L : Limits m q) :
    (U.assess (sheet L)).value = (P.group L,P.check L) := by
  simp only [assess,U.group_value,every_value,U.label_value]
  rfl

def assessCost (m q p : Nat) := p + scanBound (width m q) (p+12) + 6*width m q + 4

theorem assess_steps (cheap : U.Within p) (T : Sheet m q) :
    (U.assess T).steps ≤ assessCost m q p := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ (6*width m q)
  apply Nat.add_le_add (cheap.group T)
  apply Cost.every_steps (length_coords _ _).le
  exact fun c _ ↦ Nat.add_le_add_right (cheap.label _ _) 12

theorem assess_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) : PolyBound (fun z ↦ assessCost (m z) (q z) (p z)) :=
  let w := width_poly pm pq
  ((pp.add (scan_poly w (pp.add (PolyBound.const 12)))).add
    ((PolyBound.const 6).mul w)).add (PolyBound.const 4)

variable (pos : 0 < B) (D : Feature.Program F) (k : Nat)

def code : Code (classify P pos F k) where
  field := D
  keep _ := ⟨true,1⟩
  group v :=
    let T := load D k v
    let i := U.group T.value
    ⟨i.value,T.steps+i.steps+3⟩
  keep_value _ := rfl
  group_value v := by simp only [load_value,U.group_value]; rfl

def codeCost (m q p u : Nat) := loadCost m q p + u + 3 + p

theorem code_within (cheap : U.Within u) (short : D.Within p) :
    (U.code pos D k).Within (codeCost m q p u) := by
  constructor
  · exact fun i xs len views ↦ (short i xs len views).trans (Nat.le_add_left _ _)
  · intro v _ _
    change 1 ≤ loadCost m q p + u + 3 + p
    omega
  intro v len views
  apply le_trans _ (Nat.le_add_right _ p)
  exact Nat.add_le_add_right (Nat.add_le_add
    (load_steps D k v short len views) (cheap.group _)) 3

theorem code_poly {m q p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ codeCost (m z) (q z) (p z) (u z)) :=
  (((load_poly pm pq pp).add pu).add (PolyBound.const 3)).add pp

end Program

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
