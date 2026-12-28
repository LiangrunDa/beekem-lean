module

public import Proofs.BeeKEM.Security.CommonCostRoute
public import Proofs.BeeKEM.Security.CommonRoutePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Cost (Tick)
open IdealSecret
open Compile (Program)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open AllowedTargets (combine)

variable {P : Suite} {X σ : Type} {m q h k n L M u p v r : Nat}

section Cells

variable {J : X → Design m q k L M} (V : ∀ i, Program (J i)) (s : Fin L)

def piece : Parts (fun i ↦ cell (J i) s) where
  build i := (V i).build s
  correct i := (V i).build_value s
  check i := (V i).checked s

theorem piece_within (limit : ∀ i, (V i).Within p) :
    (piece V s).Within p (Program.last q p) :=
  ⟨fun i ↦ (limit i).build s,fun i ↦ (V i).checked_within (limit i) s⟩

end Cells

section One

variable {F : X → Component m q} {pick : RawPick P m q h X} {tag : FlexPick P m q h X}
    (V : Parts F) (U : Picker (ignoreTag pick)) (T : Picker tag)
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Code P m n σ) (B : Tagged P m n q σ) (pad : Bits n)

def raw : Raw.Machine.Code (Route.rawCells F pick hh e fill k (A.player (q+1)) pad) :=
  fun j b ↦ {
    run := fun pool w vs out ↦ dispatch V U hh (plain e) fill k (fixed q A) pad
      j b pool w (Derived.tags w.1.1.1 j) vs out
    correct := fun pool w vs out ↦ dispatch_value V U hh (plain e) fill k (fixed q A) pad
      j b pool w _ vs out }

def flex : Flex.Machine.Code (Route.flexCells F tag hh enc fill k (select B) pad) :=
  fun j b ↦ {
    run := fun pool w aux vs out ↦ dispatch V T hh (derived enc) fill k B pad
      j b pool w aux vs (enc ∘ out)
    correct := fun pool w aux vs out ↦ dispatch_value V T hh (derived enc) fill k B pad
      j b pool w aux vs (enc ∘ out) }

theorem raw_limited (part : V.Within p v) (choose : U.Within r)
    (player : A.Within (q+1) u) :
    Raw.Machine.Limited (raw V U hh e fill k A pad) (price q h (count m q h) p v r u) :=
  fun j b pool w vs out ↦ dispatch_steps V U hh (plain e) fill k (fixed q A) pad j b pool w
    (Derived.tags w.1.1.1 j) vs out part choose (fixed_fits player)

theorem flex_limited (part : V.Within p v) (choose : T.Within r)
    (player : Select.Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flex V T hh enc fill k B pad) (price q h (count m q h) p v r u) :=
  fun j b pool w aux vs out ↦ dispatch_steps V T hh (derived enc) fill k B pad j b pool w
    aux vs (enc ∘ out) part choose player

end One

section Many

variable {F : Fin L → X → Component m q} {pick : Fin L → RawPick P m q h X}
    {tag : Fin L → FlexPick P m q h X}
    (V : ∀ s, Parts (F s)) (U : ∀ s, Picker (ignoreTag (pick s))) (T : ∀ s, Picker (tag s))
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Code P m n σ) (B : Tagged P m n q σ) (pad : Bits n)

def rawBatch : Raw.Machine.Code (combine fun s ↦
    Route.rawCells (F s) (pick s) hh e fill k (A.player (q+1)) pad) :=
  fun i b ↦
    let t : Fin L × Slot q := finProdFinEquiv.symm i
    let d := raw (V t.1) (U t.1) hh e fill k A pad t.2 b
    { run := fun pool w vs out ↦
        let ans := d.run pool w vs out
        ⟨ans.value,ans.steps+8⟩
      correct := d.correct }

def flexBatch : Flex.Machine.Code (combine fun s ↦
    Route.flexCells (F s) (tag s) hh enc fill k (select B) pad) :=
  fun i b ↦
    let t : Fin L × Slot q := finProdFinEquiv.symm i
    let d := flex (V t.1) (T t.1) hh enc fill k B pad t.2 b
    { run := fun pool w aux vs out ↦
        let ans := d.run pool w aux vs out
        ⟨ans.value,ans.steps+8⟩
      correct := d.correct }

theorem rawBatch_limited (part : ∀ s, (V s).Within p v) (choose : ∀ s, (U s).Within r)
    (player : A.Within (q+1) u) :
    Raw.Machine.Limited (rawBatch V U hh e fill k A pad) (price q h (count m q h) p v r u + 8) := by
  intro i b pool w vs out
  let t : Fin L × Slot q := finProdFinEquiv.symm i
  exact Nat.add_le_add_right (raw_limited (V t.1) (U t.1) hh e fill k A pad
    (part t.1) (choose t.1) player t.2 b pool w vs out) 8

theorem flexBatch_limited (part : ∀ s, (V s).Within p v) (choose : ∀ s, (T s).Within r)
    (player : Select.Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flexBatch V T hh enc fill k B pad) (price q h (count m q h) p v r u + 8) := by
  intro i b pool w aux vs out
  let t : Fin L × Slot q := finProdFinEquiv.symm i
  exact Nat.add_le_add_right (flex_limited (V t.1) (T t.1) hh enc fill k B pad
    (part t.1) (choose t.1) player t.2 b pool w aux vs out) 8

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
