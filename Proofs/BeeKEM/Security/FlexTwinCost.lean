module

public import Proofs.BeeKEM.Security.FlexTwinFamily
public import Proofs.BeeKEM.Security.FlexEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Twin

open _root_.Proofs.BeeKEM.Security.Batch
open Machine (TimedH TimedE Covers Certificate)

section Single

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Grid P W n h N Q}

abbrev Code (D : Grid P W n h N Q) := ∀ i, Machine.Code (D i)

def decode (V : Code D) : Machine.Code (twin D) :=
  fun j b ↦
    let pos := finProdFinEquiv.symm j
    let f := V pos.1 pos.2 b
    { run := fun ps w pk vs ds ↦
        let z := f.run ps w pk vs ds
        ⟨z.value, z.steps + 5⟩
      correct := f.correct }

theorem decode_steps {V : Code D} (budget : ∀ i, Machine.Limited (V i) p) :
    Machine.Limited (decode V) (p+5) :=
  fun j b ps w pk vs ds ↦ Nat.add_le_add_right
    (budget (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 b ps w pk vs ds) 5

end Single

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q p unit : Nat → Nat}
    {D : Plans P W n h N Q}

abbrev Devices (D : Plans P W n h N Q) := ∀ z k, Code (D z k)

def compile (V : Devices D) : Machine.Devices (flatten D) :=
  fun z k ↦ decode (V z k)

def Bounded (V : Devices D) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i, Machine.Limited (V z k i) (p z)

variable {V : Devices D} {cert : Certificate P W n h N (count Q)}
    {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}

theorem compile_bounded (budget : Bounded V p) :
    Machine.Bounded (compile V) (fun z ↦ p z+5) :=
  fun z k pos ↦ decode_steps (budget z k pos)

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH (compile V) unit ∧ TimedE (compile V) unit :=
  Machine.timed ph pn (pp.add (PolyBound.const 5)) pu (compile_bounded budget)

theorem permitted (c : Covers cert unit fastH fastE)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit)
    (valid : cert (flatten D) (compile V)) (budget : Bounded V p) :
    fastH (left D) ∧ fastE (right D) :=
  c.permitted (count_poly pq) ph pn (pp.add (PolyBound.const 5)) pu valid (compile_bounded budget)

end Proofs.BeeKEM.Security.Flex.Twin
