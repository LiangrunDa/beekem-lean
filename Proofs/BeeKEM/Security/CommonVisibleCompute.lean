module

public import Proofs.BeeKEM.Security.CommonVisibleCatalog
public import Proofs.BeeKEM.Security.CommonCostRouteTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable {p d : Nat}

def copy (N : Mask m q) (z : Inputs P m q h) : Tick (Table P m q h) :=
  let values := Cost.Path.table fun a : Index m q h ↦
    (⟨reveal N z ((code m q h).symm a), 24⟩ : Tick P.PK)
  ⟨fun a ↦ values.value (code m q h a), values.steps+1⟩

def copyCost (m q h : Nat) := count m q h * 27 + 3

theorem copy_value (N : Mask m q) (z : Inputs P m q h) : (copy N z).value = reveal N z := by
  simp [copy, table_value]

theorem copy_steps (N : Mask m q) (z : Inputs P m q h) :
    (copy N z).steps ≤ copyCost m q h :=
  Nat.add_le_add_right (table_steps (p := 24) (fun _ ↦ le_rfl)) 1

abbrev Builder (C : Catalog P m q h L) := ∀ t, Source (C.menu t)

variable {C : Catalog P m q h L} (V : Builder C) (r : Fin L) (z : Inputs P m q h)

def Bounded (p : Nat) : Prop := ∀ t, (V t).Within p

def assemble : Nat → Tick (Table P m q h)
  | 0 => copy ⟨fun _ ↦ false,fun _ ↦ false⟩ z
  | d+1 =>
    let prev := assemble d
    let bits := (V prev.value).build r
    let next := copy bits.value z
    ⟨next.value,prev.steps + bits.steps + next.steps + 4⟩

theorem assemble_value (d : Nat) :
    (assemble V r z d).value = recover (C.rules r).run z d := by
  induction d with
  | zero => exact copy_value _ _
  | succ d ih =>
    simp only [assemble, copy_value, Source.correct, ih]
    unfold recover
    rw [Function.iterate_succ_apply']
    rfl

def work (m q h p d : Nat) := copyCost m q h + d*(p+copyCost m q h+4)

theorem assemble_steps (ok : Bounded V p) (d : Nat) :
    (assemble V r z d).steps ≤ work m q h p d := by
  induction d with
  | zero =>
    rw [work,Nat.zero_mul,add_zero,assemble]
    exact copy_steps _ _
  | succ d ih =>
    simp only [assemble, work, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ih (ok _ r))
      (copy_steps _ _)) 4

theorem work_poly {m q h p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound (fun z ↦ work (m z) (q z) (h z) (p z) (Rule.rounds (m z) (q z))) := by
  have n := ((sizes_poly pm pq ph).mul (PolyBound.const 27)).add (PolyBound.const 3)
  have d := (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  exact n.add (d.mul ((pp.add n).add (PolyBound.const 4)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
