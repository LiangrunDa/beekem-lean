module

public import Proofs.BeeKEM.Security.CommonCostRouteCell
public import Proofs.BeeKEM.Security.CommonVisiblePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter

open Cost (Tick)
open IdealSecret
open Route.Meter (Parts Picker ignoreTag)
open Select.Meter.Actor (Code select)
open Select.Meter.Log (fillBound fill_poly)
open AllowedTargets (combine)

variable {P : Suite} {X σ : Type} {m q h n L u p v r : Nat}

abbrev Plain (pick : Original P m q h X) := ∀ row, Picker (ignoreTag (pick row))

abbrev Exported (pick : Visible.Tagged P m q h X) := ∀ row, Picker (pick row)

def reveal (vs : Fin h → Version P) : Tick (KeyRow P h) :=
  Cost.Path.table (fun l ↦ ⟨(vs l).focus,2⟩)

theorem reveal_value (vs : Fin h → Version P) : (reveal vs).value = exposedKeys vs := by
  simp only [reveal,Cost.Path.table_value]
  rfl

theorem reveal_steps (vs : Fin h → Version P) : (reveal vs).steps ≤ fillBound h 2 :=
  Cost.Path.table_steps (f := fun l ↦ ⟨(vs l).focus,2⟩) (p := 2) (fun _ ↦ le_rfl)

def price (q h N p v r u : Nat) := fillBound h 2 + Route.Meter.price q h N p v r u + 3

theorem price_poly {q h N p v r u : Nat → Nat}
    (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pv : PolyBound v) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (h z) (N z) (p z) (v z) (r z) (u z)) :=
  ((fill_poly ph (PolyBound.const 2)).add (Route.Meter.price_poly pq ph pn pp pv pr pu)).add
    (PolyBound.const 3)

section One

variable {F : X → Component m q} {pick : Original P m q h X} {tag : Visible.Tagged P m q h X}
    (V : Parts F) (U : Plain pick) (T : Exported tag)
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Code P m n σ) (B : Select.Meter.Actor.Tagged P m n q σ) (pad : Bits n)

def raw : Raw.Machine.Code (Visible.rawCells F pick hh e fill k (A.player (q+1)) pad) :=
  fun j b ↦ {
    run := fun pool w vs out ↦
      let row := reveal vs
      let x := (Route.Meter.raw V (U row.value) hh e fill k A pad j b).run pool w vs out
      ⟨x.value,row.steps+x.steps+3⟩
    correct := fun pool w vs out ↦ by
      dsimp only
      rw [reveal_value vs]
      exact (Route.Meter.raw V (U (exposedKeys vs)) hh e fill k A pad j b).correct pool w vs out }

def flex : Flex.Machine.Code (Visible.flexCells F tag hh enc fill k (select B) pad) :=
  fun j b ↦ {
    run := fun pool w aux vs out ↦
      let row := reveal vs
      let x := (Route.Meter.flex V (T row.value) hh enc fill k B pad j b).run pool w aux vs out
      ⟨x.value,row.steps+x.steps+3⟩
    correct := fun pool w aux vs out ↦ by
      dsimp only
      rw [reveal_value vs]
      exact (Route.Meter.flex V (T (exposedKeys vs)) hh enc fill k B pad j b).correct
        pool w aux vs out }

theorem raw_limited (part : V.Within p v) (choose : ∀ row, (U row).Within r)
    (player : A.Within (q+1) u) :
    Raw.Machine.Limited (raw V U hh e fill k A pad) (price q h (count m q h) p v r u) :=
  fun j b pool w vs out ↦ Nat.add_le_add_right (Nat.add_le_add (reveal_steps vs)
    (Route.Meter.raw_limited V (U (reveal vs).value) hh e fill k A pad
      part (choose _) player j b pool w vs out)) 3

theorem flex_limited (part : V.Within p v) (choose : ∀ row, (T row).Within r)
    (player : Select.Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flex V T hh enc fill k B pad) (price q h (count m q h) p v r u) :=
  fun j b pool w aux vs out ↦ Nat.add_le_add_right (Nat.add_le_add (reveal_steps vs)
    (Route.Meter.flex_limited V (T (reveal vs).value) hh enc fill k B pad
      part (choose _) player j b pool w aux vs out)) 3

end One

section Many

variable {F : Fin L → X → Component m q} {pick : Fin L → Original P m q h X}
    {tag : Fin L → Visible.Tagged P m q h X}
    (V : ∀ s, Parts (F s)) (U : ∀ s, Plain (pick s)) (T : ∀ s, Exported (tag s))
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Code P m n σ) (B : Select.Meter.Actor.Tagged P m n q σ) (pad : Bits n)

def rawBatch : Raw.Machine.Code (combine fun s ↦
    Visible.rawCells (F s) (pick s) hh e fill k (A.player (q+1)) pad) :=
  fun i b ↦
    let t : Fin L × Slot q := finProdFinEquiv.symm i
    let d := raw (V t.1) (U t.1) hh e fill k A pad t.2 b
    { run := fun pool w vs out ↦
        let ans := d.run pool w vs out
        ⟨ans.value,ans.steps+8⟩
      correct := d.correct }

def flexBatch : Flex.Machine.Code (combine fun s ↦
    Visible.flexCells (F s) (tag s) hh enc fill k (select B) pad) :=
  fun i b ↦
    let t : Fin L × Slot q := finProdFinEquiv.symm i
    let d := flex (V t.1) (T t.1) hh enc fill k B pad t.2 b
    { run := fun pool w aux vs out ↦
        let ans := d.run pool w aux vs out
        ⟨ans.value,ans.steps+8⟩
      correct := d.correct }

theorem rawBatch_limited (part : ∀ s, (V s).Within p v) (choose : ∀ s row, (U s row).Within r)
    (player : A.Within (q+1) u) :
    Raw.Machine.Limited (rawBatch V U hh e fill k A pad) (price q h (count m q h) p v r u + 8) := by
  intro i b pool w vs out
  let t : Fin L × Slot q := finProdFinEquiv.symm i
  exact Nat.add_le_add_right (raw_limited (V t.1) (U t.1) hh e fill k A pad
    (part t.1) (choose t.1) player t.2 b pool w vs out) 8

theorem flexBatch_limited (part : ∀ s, (V s).Within p v) (choose : ∀ s row, (T s row).Within r)
    (player : Select.Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flexBatch V T hh enc fill k B pad) (price q h (count m q h) p v r u + 8) := by
  intro i b pool w aux vs out
  let t : Fin L × Slot q := finProdFinEquiv.symm i
  exact Nat.add_le_add_right (flex_limited (V t.1) (T t.1) hh enc fill k B pad
    (part t.1) (choose t.1) player t.2 b pool w aux vs out) 8

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Meter
