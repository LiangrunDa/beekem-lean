module

public import Proofs.BeeKEM.Security.PhaseCostTeachGroup
public import Proofs.BeeKEM.Security.PhaseLearningTeachStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter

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
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Cost (scanBound scan_poly someOf someOf_steps)
open Select.Meter (first first_value first_steps)
open Select.Meter.Log (some_value)
open Compile (AccessCode unrestricted Checker)

open Lottery.AddressSampler (rank encode encode_value encode_steps)

variable {m q B W p u c : Nat} {F : Pack.Feature m q W}

namespace Group

def firstFeature (D : Pack.Feature.Program F) : Grouping m q (W+1) where
  pos := Nat.succ_pos _
  group x := match target q x with
    | none => 0
    | some i => (F.get i (Pack.throughRow i x.log)).succ
  run x :=
    let row := locate q x
    match row.value with
    | none => ⟨0,row.steps+4⟩
    | some i =>
      let xs := Slicer.through.take i x.log
      let e := D.run i xs.value
      ⟨e.value.succ,row.steps+xs.steps+e.steps+5⟩
  correct x := by
    simp only [locate_value]
    cases target q x
    · rfl
    simp only [Slicer.value,D.value]
  stable x y st := by
    rw [← target_eq st]
    cases sel : target q x
    · rfl
    simp only [st.through_of_mark (Learning.active (found sel))]

theorem firstFeature_within {D : Pack.Feature.Program F} (cheap : D.Within p) :
    (firstFeature D).Within (locateCost q + Slicer.price q + p + 5) := by
  intro x len views
  have row := locate_steps x len
  simp only [firstFeature]
  cases (locate q x).value with
  | none => simp only; omega
  | some i =>
    obtain ⟨l,h⟩ := Slicer.through.limits i x.log len views
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add row (Slicer.through_within i x.log len views)) (cheap i _ l h)) 5

def flags (q : Nat) (users : Vector (User m) c) : Grouping m q (2^c) where
  pos := by positivity
  group x := rank c fun j ↦ (Learning.least q x).initial users[j.val]
  run x :=
    let mask := close q x
    let bits := Cost.Path.table fun j : Fin c ↦ ⟨mask.value.initial users[j.val],4⟩
    let r := encode bits.value
    ⟨r.value,mask.steps+bits.steps+r.steps+3⟩
  correct _ := by simp only [table_value,close_value,encode_value]
  stable _ _ h := by rw [h.least_eq]

def flagsCost (m q c : Nat) := closeBound m q (q+1) + fillBound c 4 + (8*c+2) + 3

theorem flags_within (q : Nat) (users : Vector (User m) c) :
    (flags q users).Within (flagsCost m q c) := by
  intro x len views
  simp only [flags,encode_steps]
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (8*c+2)
  apply Nat.add_le_add (close_steps q x len views)
  apply table_steps
  intro j
  exact le_rfl

theorem flags_poly {m q c : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pc : PolyBound c) : PolyBound (fun z ↦ flagsCost (m z) (q z) (c z)) :=
  (((close_poly pm pq (pq.add (PolyBound.const 1))).add (fill_poly pc (PolyBound.const 4))).add
    (((PolyBound.const 8).mul pc).add (PolyBound.const 2))).add (PolyBound.const 3)

def product (G : Grouping m q B) (H : Grouping m q c) : Grouping m q (B*c) where
  pos := Nat.mul_pos G.pos H.pos
  group v := finProdFinEquiv (G.group v,H.group v)
  run v :=
    let a := G.run v
    let b := H.run v
    ⟨finProdFinEquiv (a.value,b.value),a.steps+b.steps+6⟩
  correct _ := by simp only [G.correct,H.correct]
  stable _ _ h := by rw [G.stable h,H.stable h]

theorem product_within {G : Grouping m q B} {H : Grouping m q c} (a : G.Within p)
    (b : H.Within u) : (product G H).Within (p+u+6) :=
  fun x l h ↦ Nat.add_le_add_right (Nat.add_le_add (a x l h) (b x l h)) 6

end Group

namespace Grouping

variable (G : Grouping m q B)

def plan (F : Pack.Feature m q W) : Plan m q B W := ⟨G.pos,F,fun _ ↦ true,G.group⟩

theorem stable_plan (F : Pack.Feature m q W) : (G.plan F).Stable :=
  fun _ _ h ↦ ⟨rfl,G.stable h⟩

def code (D : Pack.Feature.Program F) : Code (G.plan F) :=
  ⟨D,fun _ ↦ ⟨true,1⟩,G.run,fun _ ↦ rfl,G.correct⟩

theorem code_within {G : Grouping m q B} {D : Pack.Feature.Program F} (a : G.Within p)
    (b : D.Within u) : (G.code D).Within (p+u+1) := by
  constructor
  · exact fun s xs l h ↦ (b s xs l h).trans (by omega)
  · exact fun _ _ _ ↦ Nat.le_add_left _ _
  exact fun x l h ↦ (a x l h).trans (by omega)

end Grouping

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
