module

public import Proofs.BeeKEM.Security.CommonPackCostOnline
public import Proofs.BeeKEM.Security.CommonPackCostProbe
public import Proofs.BeeKEM.Security.CommonPackBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

variable {P : Suite} {σ : Type} {n m q h B p u : Nat}

structure UnitCode (D : Block m q B) where
  table : Routine D.table
  slice : Slicer D.slice
  use : Compile.AccessCode D.use

namespace UnitCode

variable {D : Block m q B} (V : UnitCode D) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (pad : Bits n) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (A : Code P m n σ) (T : Tagged P m n q σ) {Y : Derived.Tagged P n m q}

structure Within (p : Nat) : Prop where
  table : V.table.Within p
  slice : V.slice.Within p
  use : V.use.Within p

def design : Program (D.design k) := V.table.program V.slice D.pos k V.use

theorem design_within (cheap : V.Within p) :
    (V.design k).Within (Routine.price m q B p p p) :=
  V.table.program_within V.slice D.pos k V.use cheap.table cheap.slice cheap.use

def locator : Locator (D.locate hh g fill k (select T) pad e) :=
  (V.table.scan.locator V.slice hh g fill k T pad).checked e

def locate (same : select T = Y) : Locator (D.locate hh g fill k Y pad e) where
  group := (V.locator hh g fill k pad e T).group
  solve := (V.locator hh g fill k pad e T).solve
  group_value := by rw [← same]; exact (V.locator hh g fill k pad e T).group_value
  solve_value := by rw [← same]; exact (V.locator hh g fill k pad e T).solve_value

def findCost (n m q h p u : Nat) := Locator.price n m q h (Scanner.price m q h p p u)

theorem locate_within (same : select T = Y) (cheap : V.Within p) (acting : Actor.Fits T u) :
    (V.locate hh g fill k pad e T same).Within (findCost n m q h p u) := by
  have limit := V.table.scan.locator_within V.slice hh g fill k T pad
    (V.table.scan_within cheap.table) cheap.slice acting
  have price := Locator.checked_within e _ limit
  exact ⟨price.group,price.solve⟩

def raw : (probe : Bool) → Raw.Machine.Code (D.original hh fill k pad e (A.player (q+1)) probe)
  | false => rawBatch (V.locator hh (plain e) fill k pad e (fixed q A))
      (V.design k) hh fill pad e A
  | true => Observation.rawProbe
      (V.locate hh (plain e) fill k pad e (fixed q (Compile.Track.wrap A (q+1)))
        (Y := fun _ ↦ Mass.track (A.player (q+1))) (funext fun _ ↦ Compile.Track.track A _))
      (V.design k) (Checker.unconditional m) hh fill pad e A

def flex : (probe : Bool) →
    Flex.Machine.Code (D.exported hh fill k pad e enc (select T) probe)
  | false => flexBatch (V.locator hh (derived enc) fill k pad e T)
      (V.design k) hh fill pad enc T
  | true => Observation.flexProbe
      (V.locate hh (derived enc) fill k pad e (Compile.Track.labels T) (Compile.Track.tracked T))
      (V.design k) (Checker.unconditional m) hh fill pad enc T

def cost (n m q h B p u : Nat) : Bool → Nat
  | false => total q h (count m q h) (Routine.price m q B p p p) (findCost n m q h p u) u
  | true => Observation.cost q h (count m q h) (Routine.price m q B p p p) 1
      (findCost n m q h p (u+4)) u

theorem raw_limited (probe : Bool) (cheap : V.Within p) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (V.raw hh fill k pad e A probe) (cost n m q h B p u probe) := by
  cases probe
  · exact rawBatch_limited (V.locator hh (plain e) fill k pad e (fixed q A))
      (V.design k) hh fill pad e A
      (V.locate_within hh (plain e) fill k pad e (fixed q A) rfl cheap (fixed_fits acting))
      (V.design_within k cheap) acting
  · exact Observation.rawProbe_steps _ (V.design k) (Checker.unconditional m) hh fill pad e A
      (V.locate_within hh (plain e) fill k pad e (fixed q (Compile.Track.wrap A (q+1)))
        (Y := fun _ ↦ Mass.track (A.player (q+1))) (funext fun _ ↦ Compile.Track.track A _)
        cheap (fixed_fits (Compile.Track.within A acting)))
      (V.design_within k cheap) Checker.unconditional_within acting

theorem flex_limited (probe : Bool) (cheap : V.Within p) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (V.flex hh fill k pad e enc T probe) (cost n m q h B p u probe) := by
  cases probe
  · exact flexBatch_limited (V.locator hh (derived enc) fill k pad e T)
      (V.design k) hh fill pad enc T
      (V.locate_within hh (derived enc) fill k pad e T rfl cheap acting)
      (V.design_within k cheap) acting
  · exact Observation.flexProbe_steps _ (V.design k) (Checker.unconditional m) hh fill pad enc T
      (V.locate_within hh (derived enc) fill k pad e (Compile.Track.labels T)
        (Compile.Track.tracked T) cheap (Compile.Track.fits T acting))
      (V.design_within k cheap) Checker.unconditional_within acting

section Family

variable {n m q h B p u : Nat → Nat}

theorem find_poly (pn : PolyBound n) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ findCost (n z) (m z) (q z) (h z) (p z) (u z)) :=
  Locator.price_poly pn pm pq ph (Scanner.price_poly pm pq ph pp pp pu)

theorem cost_poly (pn : PolyBound n) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (pp : PolyBound p) (pu : PolyBound u) (probe : Bool) :
    PolyBound (fun z ↦ cost (n z) (m z) (q z) (h z) (B z) (p z) (u z) probe) := by
  have rule := Routine.price_poly pm pq pb pp pp pp
  cases probe
  · exact total_poly pq ph (sizes_poly pm pq ph) rule (find_poly pn pm pq ph pp pu) pu
  · exact Observation.cost_poly pq ph (sizes_poly pm pq ph) rule (PolyBound.const 1)
      (find_poly pn pm pq ph pp (pu.add (PolyBound.const 4))) pu

end Family

end UnitCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
