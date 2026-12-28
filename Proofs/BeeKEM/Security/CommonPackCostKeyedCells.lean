module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Select.Meter.Log (fill_poly)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)
open AllowedTargets (combine)

variable {P : Suite} {σ : Type} {m q h B n p u : Nat}
    {D : Policy P m q h B} {F : Policy.Family P m q h B}
    (V : Routine D) (Z : Builder F) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (pad : Bits n) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (A : Code P m n σ) (T : Tagged P m n q σ) (probe : Bool)
    (j : Slot q) (b : Bool) (i : Fin B) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

def inspect : Tick Bool :=
  let a := Pack.Meter.load j pool w aux vs d
  let y := Builder.run Z hh g fill k T pad e probe j b i a.value
  ⟨y.value,a.steps+y.steps+3⟩

theorem inspect_value :
    (inspect Z hh g fill k pad e T probe j b i pool w aux vs d).value =
      Pack.run (Policy.locate F hh g fill k (Actor.select T) pad e)
        (Keyed.active mask (Policy.cells F k probe) k hh g fill (Actor.select T) pad)
        j b i ⟨pool,w,Function.update (Derived.tags w.1.1.1) j aux,vs,d⟩ := by
  simp only [inspect,Builder.run_value,Pack.Meter.load_value]

def cellCost (n m q h B p u : Nat) (probe : Bool) :=
  Pack.Meter.inputCost q h + Builder.fee n m q h B p u probe + 3

theorem inspect_steps (limit : Builder.Within Z p) (acting : Actor.Fits T u) :
    (inspect Z hh g fill k pad e T probe j b i pool w aux vs d).steps ≤
      cellCost n m q h B p u probe :=
  Nat.add_le_add_right (Nat.add_le_add (Pack.Meter.load_steps j pool w aux vs d)
    (Builder.run_steps Z hh g fill k T pad e probe j b i _ limit acting)) 3

def original (D : Policy P m q h B) (a : Player P n m) :=
  let U := fun _ : Slot q → P.PK ↦ D
  combine (Keyed.original mask (Policy.cells U k probe) k
    (Policy.locate U hh (plain e) fill k (fun _ ↦ a) pad e) hh fill pad e a)

def exported (F : Policy.Family P m q h B) (a : Derived.Tagged P n m q) :=
  combine (Keyed.exported mask (Policy.cells F k probe) k
    (Policy.locate F hh (derived enc) fill k a pad e) hh fill pad enc a)

def rawCode : Raw.Machine.Code (original hh fill k pad e probe D (A.player (q+1))) :=
  fun idx c ↦
    let loc : Fin B × Slot q := finProdFinEquiv.symm idx
    { run := fun ps side versions out ↦
        let z := inspect (Builder.constant V) hh (plain e) fill k pad e (fixed q A) probe
          loc.2 c loc.1 ps side (Derived.tags side.1.1.1 loc.2) versions out
        ⟨z.value,z.steps+8⟩
      correct := by
        intro ps side versions out
        dsimp only
        rw [inspect_value,Function.update_eq_self]
        rfl }

def flexCode : Flex.Machine.Code (exported hh fill k pad e enc probe F (Actor.select T)) :=
  fun idx c ↦
    let loc : Fin B × Slot q := finProdFinEquiv.symm idx
    { run := fun ps side tag versions out ↦
        let z := inspect Z hh (derived enc) fill k pad e T probe
          loc.2 c loc.1 ps side tag versions (enc ∘ out)
        ⟨z.value,z.steps+8⟩
      correct := fun ps side tag versions out ↦ inspect_value Z hh (derived enc) fill k pad e T
        probe loc.2 c loc.1 ps side tag versions (enc ∘ out) }

def bound (n m q h B p u : Nat) (probe : Bool) := cellCost n m q h B p u probe + 8

theorem rawCode_steps (limit : V.Within p) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (rawCode V hh fill k pad e A probe) (bound n m q h B p u probe) := by
  intro idx c ps side versions out
  let loc : Fin B × Slot q := finProdFinEquiv.symm idx
  exact Nat.add_le_add_right (inspect_steps (Builder.constant V) hh (plain e) fill k pad e
    (fixed q A) probe loc.2 c loc.1 ps side (Derived.tags side.1.1.1 loc.2) versions out
    (Builder.constant_within limit) (fixed_fits acting)) 8

theorem flexCode_steps (limit : Builder.Within Z p) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexCode Z hh fill k pad e enc T probe) (bound n m q h B p u probe) := by
  intro idx c ps side tag versions out
  let loc : Fin B × Slot q := finProdFinEquiv.symm idx
  exact Nat.add_le_add_right (inspect_steps Z hh (derived enc) fill k pad e T probe
    loc.2 c loc.1 ps side tag versions (enc ∘ out) limit acting) 8

def raw : (flag : Bool) → Raw.Machine.Code (D.original hh fill k pad e (A.player (q+1)) flag)
  | false => rawCode V hh fill k pad e A false
  | true => moveRaw (congrArg (original hh fill k pad e true D) (Compile.Track.track A (q+1)))
      (rawCode V hh fill k pad e (Compile.Track.wrap A (q+1)) true)

def flex : (flag : Bool) →
    Flex.Machine.Code (Policy.exported F hh fill k pad e enc (Actor.select T) flag)
  | false => flexCode Z hh fill k pad e enc T false
  | true => moveFlex (congrArg (exported hh fill k pad e enc true F) (Compile.Track.tracked T))
      (flexCode Z hh fill k pad e enc (Compile.Track.labels T) true)

def cost (n m q h B p u : Nat) (probe : Bool) :=
  bound n m q h B p (if probe then u+4 else u) probe

theorem raw_limited (limit : V.Within p) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (raw V hh fill k pad e A probe) (cost n m q h B p u probe) := by
  cases probe
  · exact rawCode_steps V hh fill k pad e A false limit acting
  · exact moveRaw_steps (congrArg (original hh fill k pad e true D) (Compile.Track.track A (q+1)))
      (rawCode_steps V hh fill k pad e _ true limit (Compile.Track.within A acting))

theorem flex_limited (limit : Builder.Within Z p) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flex Z hh fill k pad e enc T probe) (cost n m q h B p u probe) := by
  cases probe
  · exact flexCode_steps Z hh fill k pad e enc T false limit acting
  · exact moveFlex_steps (congrArg (exported hh fill k pad e enc true F) (Compile.Track.tracked T))
      (flexCode_steps Z hh fill k pad e enc _ true limit (Compile.Track.fits T acting))

theorem cost_poly {n m q h B p u : Nat → Nat}
    (pn : PolyBound n) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (n z) (m z) (q z) (h z) (B z) (p z) (u z) probe) := by
  let labels := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let inputs := (labels.add (fill_poly ph (PolyBound.const 4))).add (PolyBound.const 6)
  have player : PolyBound (fun z ↦ if probe then u z+4 else u z) := by
    cases probe
    · exact pu
    · exact pu.add (PolyBound.const 4)
  let work := Builder.fee_poly probe pn pm pq ph pb pp player
  exact ((inputs.add work).add (PolyBound.const 3)).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
