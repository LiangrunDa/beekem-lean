module

public import Proofs.BeeKEM.Security.CommonPackCostLocator
public import Proofs.BeeKEM.Security.CommonPackPrefix
public import Proofs.BeeKEM.Security.WideScaling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open Cost (Tick)
open Cost.Path (table table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Search (Init Step)

open IdealSecret
open Select.Meter.Log (testAll testAll_value testAll_steps testBound test_poly)

variable {P : Suite} {n m q h L B p : Nat} (e : P.SK ↪ Bits n) (x : Draw P m q h)

def same (a c : Address m q h) : Tick Bool :=
  let r := x.1 a
  let s := x.1 c
  if r.1 = s.1 then
    let t := e r.2
    let u := e s.2
    let y := testAll n fun i ↦ ⟨decide (t i = u i),4⟩
    ⟨y.value,y.steps+12⟩
  else ⟨true,7⟩

theorem same_value (a c : Address m q h) :
    (same e x a c).value = true ↔ ((x.1 a).1 = (x.1 c).1 → e (x.1 a).2 = e (x.1 c).2) := by
  simp only [same]
  split
  · rename_i eq
    simp only [testAll_value,List.all_eq_true,List.mem_finRange,forall_true_left,
      decide_eq_true_eq,eq,funext_iff]
  · rename_i ne
    simp [ne]

theorem same_steps (a c : Address m q h) :
    (same e x a c).steps ≤ testBound n 4 + 12 := by
  simp only [same]
  split
  · apply Nat.add_le_add_right _ 12
    apply testAll_steps
    exact fun _ ↦ le_rfl
  · change 7 ≤ _
    omega

def audit : Tick Bool :=
  testAll (count m q h) fun i ↦ testAll (count m q h) fun j ↦
    let y := same e x ((code m q h).symm i) ((code m q h).symm j)
    ⟨y.value,y.steps+16⟩

theorem audit_value : (audit e x).value = agrees e x := by
  apply Bool.eq_iff_iff.mpr
  simp only [audit,testAll_value,List.all_eq_true,List.mem_finRange,forall_true_left,
    same_value,agrees,decide_eq_true_eq]
  constructor
  · intro ok a c
    simpa only [Equiv.symm_apply_apply] using ok (code m q h a) (code m q h c)
  · exact fun ok _ _ ↦ ok _ _

def auditCost (n m q h : Nat) :=
  testBound (count m q h) (testBound (count m q h) (testBound n 4+12+16))

theorem audit_steps : (audit e x).steps ≤ auditCost n m q h :=
  testAll_steps fun _ ↦ testAll_steps fun _ ↦ Nat.add_le_add_right (same_steps e x _ _) 16

namespace Locator

variable {R : Decoder P n m q h L B} (C : Locator R)

def checked : Locator (Pack.checked e R) where
  group := C.group
  group_value := C.group_value
  solve j b i v :=
    let y := audit e v.side.1.1.1
    if y.value then
      let z := C.solve j b i v
      ⟨z.value,y.steps+z.steps+4⟩
    else ⟨none,y.steps+4⟩
  solve_value j b i v := by
    simp only [audit_value,Pack.checked]
    split <;> simp only [C.solve_value]

def price (n m q h p : Nat) := auditCost n m q h + p + 4

theorem checked_within (cheap : C.Within p) : (C.checked e).Within (price n m q h p) where
  group j b r := (cheap.group j b r).trans (by unfold price; omega)
  solve j b i v := by
    have first := audit_steps e v.side.1.1.1
    simp only [checked,price]
    split
    · exact Nat.add_le_add_right (Nat.add_le_add first (cheap.solve j b i v)) 4
    · exact Nat.add_le_add_right (first.trans (Nat.le_add_right _ _)) 4

theorem price_poly {n m q h p : Nat → Nat} (pn : PolyBound n) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (n z) (m z) (q z) (h z) (p z)) :=
  let tableSize := sizes_poly pm pq ph
  let cmp := ((test_poly pn (PolyBound.const 4)).add (PolyBound.const 12)).add (PolyBound.const 16)
  ((test_poly tableSize (test_poly tableSize cmp)).add pp).add (PolyBound.const 4)

end Locator

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
