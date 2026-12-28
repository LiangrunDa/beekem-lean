module

public import Proofs.BeeKEM.Security.FlexLaterCache

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later.Meter

open Cost (Tick)
open Wide.Meter (prepare prepare_row prepare_steps)
open Derived.Meter (register register_value register_steps)
open Varying (Reserve)
open Varying.Meter (grids grids_value grids_steps)
open IdealSecret

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (fill : P.SK)
    (k : Nat) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n) (pad : Bits n)
    (i j : Slot q) (b : Bool) (ps : Index m q h → P.PK)
    (w : Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → P.DK)

def row : Tick Bool :=
  let x := w.1.1.1
  if j ≤ i then
    drive hh fill i x k A enc pad w.1.1.2 b (register j x aux) (grids j x w.2 d)
      (prepare fill j ps x vs false)
  else
    drive hh fill i x k A enc pad w.1.1.2 b (register i x (Derived.tags x i))
      (grids i x w.2 (w.2 i)) (fromSide fill i x)

theorem row_value :
    (row hh fill k A enc pad i j b ps w aux vs d).value =
      (programs hh fill k A enc pad i j b).observe ps w aux vs d := by
  simp only [row, programs]
  split
  · rw [drive_value, register_value, grids_value, prepare_row]
    rfl
  · rw [drive_value, independent_tags, independent_grid, fromSide_value]
    rfl

def code : Flex.Twin.Code (programs hh fill k A enc pad) :=
  fun target line branch ↦ {
    run := row hh fill k A enc pad target line branch
    correct := row_value hh fill k A enc pad target line branch }

theorem limited (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    Flex.Machine.Limited (code hh fill k A enc pad i) (bound q h (count m q h)) := by
  intro line branch pool s a v z
  change (row hh fill k A enc pad i line branch pool s a v z).steps ≤ _
  simp only [row]
  split
  · exact drive_steps hh fill i _ k A enc pad _ _ queries (register_steps line _ a)
      (grids_steps line z _ _) (prepare_steps fill line pool _ v false)
  · exact drive_steps hh fill i _ k A enc pad _ _ queries (register_steps i _ _)
      (grids_steps i _ _ _) (fromSide_steps fill i _)

theorem compile_limit (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    Flex.Machine.Limited (Flex.Twin.decode (code hh fill k A enc pad))
      (bound q h (count m q h)+5) :=
  Flex.Twin.decode_steps (fun target ↦ limited hh fill k A enc pad target queries)

end Proofs.BeeKEM.Security.Live.Wide.Later.Meter
