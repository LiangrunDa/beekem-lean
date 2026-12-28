module

public import Proofs.BeeKEM.Security.CommonVisibleCompute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable {p : Nat} {C : Catalog P m q h L} (V : Builder C) (k : Nat)
    (r : Fin L) (now : KeyRow P h)

def raw : Picker (ignoreTag (rawChoices (C.original k) (Rule.rounds m q) id r now)) :=
  rawPicker (fun j ps x ↦ assemble V r (trial now j ps x) (Rule.rounds m q))
    (fun _ _ _ ↦ assemble_value ..)

theorem raw_bound (ok : Bounded V p) :
    (raw V k r now).Within (work m q h p (Rule.rounds m q)) :=
  fun _ _ _ _ ↦ assemble_steps V r _ ok _

variable {D : Tags P q → Catalog P m q h L} (W : ∀ t, Builder (D t))

def flex : Picker (flexChoices (Catalog.exported D k) (Rule.rounds m q) Prod.mk r now) where
  run j ps x y :=
    let tags := Derived.Meter.register j x y
    let result := assemble (W tags.value) r (trial now j ps x) (Rule.rounds m q)
    ⟨(tags.value,result.value),tags.steps+result.steps+4⟩
  correct _ _ _ _ := by
    simp only [assemble_value, Derived.Meter.register_value]
    rfl

def fee (m q h p : Nat) := (q+1)*6+2 + work m q h p (Rule.rounds m q) + 4

theorem flex_bound (ok : ∀ t, Bounded (W t) p) :
    (flex k r now W).Within (fee m q h p) :=
  fun j _ x y ↦ Nat.add_le_add_right (Nat.add_le_add (Derived.Meter.register_steps j x y)
    (assemble_steps _ r _ (ok _) _)) 4

theorem fee_poly {m q h p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) : PolyBound (fun z ↦ fee (m z) (q z) (h z) (p z)) :=
  let u := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  (u.add (work_poly pm pq ph pp)).add (PolyBound.const 4)

def program (t : Table P m q h) : Compile.Program (C.original k t) :=
  (V t).program (Compile.unrestricted m) k

theorem program_bound (t : Table P m q h) (ok : Bounded V p) :
    (program V k t).Within (Source.price m q L p 1) :=
  (V t).within _ _ (ok t) Compile.AccessCode.unrestricted_within

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
