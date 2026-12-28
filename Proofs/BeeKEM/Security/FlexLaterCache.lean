module

public import Proofs.BeeKEM.Security.FlexLaterRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps arrayBound)
open Wide.Meter (Cache prepareBound send send_value send_steps)
open Derived.Meter (register register_value register_steps)
open Varying (Reserve Grid matrix)
open Varying.Meter (grids grids_value grids_steps gridBound)
open IdealSecret

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (fill : P.SK)
    (i : Slot q) (x : Draw P m q h)

def stageRow (s : Slot q) : Tick (Fin h → Version P) :=
  Cost.Path.table (send fill x (table x) s (if s.val < i.val+1 then h else 0))

theorem stageRow_value (s : Slot q) :
    (stageRow fill i x s).value = bulk fill x (i.val+1) s := by
  simp only [stageRow, table_value, send_value, bulk]

theorem stageRow_steps (s : Slot q) :
    (stageRow fill i x s).steps ≤ arrayBound h (count m q h) + 4 :=
  (table_steps (send_steps fill x (table x) s _)).trans (Nat.le_add_right _ _)

def fromSide : Tick (Cache P m q h) :=
  let rows := Cost.Path.table (stageRow fill i x)
  ⟨⟨table x, rows.value⟩, rows.steps + 3 * Wide.Meter.draws q h (count m q h) + 4⟩

theorem fromSide_value : (fromSide fill i x).value.inputs hh = stage hh fill x (i.val+1) := by
  simp only [fromSide, Cache.inputs, table_value, stageRow_value, stage]

theorem fromSide_steps :
    (fromSide fill i x).steps ≤ prepareBound q h (count m q h) := by
  have small := table_steps (stageRow_steps fill i x)
  exact Nat.add_le_add_right (Nat.add_le_add_right (small.trans (Nat.le_add_left _ _)) _) _

theorem independent_grid (a : Grid P q h) :
    (grids i x a (a i)).value = matrix x a (i.val+1) := by
  rw [grids_value]
  funext j
  by_cases eq : j = i
  · simp [Varying.blend, eq, matrix]
  · simp only [Varying.blend, Function.update_of_ne eq, matrix]
    have ne := mt Fin.ext eq
    split_ifs <;> first | rfl | omega

theorem independent_tags : (register i x (Derived.tags x i)).value = Derived.tags x := by
  rw [register_value, Function.update_eq_self]

variable (k : Nat) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n) (pad : Bits n)
    (p : Position.Prefix (Bits n) (q+1)) (b : Bool)

def drive (ids : Tick (Slot q → P.PK)) (a : Tick (Grid P q h)) (c : Tick (Cache P m q h)) :
    Tick Bool :=
  let keys := load hh i x
  let result := play fill keys.value c.value hh k (FlexEnd.At.cut i b) (Position.extend p pad)
    (FlexEnd.value hh enc a.value) (A ids.value)
  ⟨result.value, keys.steps + ids.steps + a.steps + c.steps + result.steps + 12⟩

theorem drive_value (ids : Tick (Slot q → P.PK)) (a : Tick (Grid P q h))
    (c : Tick (Cache P m q h)) :
    (drive hh fill i x k A enc pad p b ids a c).value =
      execute hh fill k A enc pad i (book hh i x) (c.value.inputs hh) ids.value a.value p b := by
  simp only [drive, load_value, play_value]
  rfl

def bound (q h N : Nat) := q * 8 + 2 + ((q+1)*6+2) + gridBound q h +
  prepareBound q h N + playBound q h N + 12

theorem drive_steps (queries : ∀ t, Game.QueryBound (A t) (q+1))
    {ids : Tick (Slot q → P.PK)} {a : Tick (Grid P q h)} {c : Tick (Cache P m q h)}
    (idsBound : ids.steps ≤ (q+1)*6+2) (grid : a.steps ≤ gridBound q h)
    (cache : c.steps ≤ prepareBound q h (count m q h)) :
    (drive hh fill i x k A enc pad p b ids a c).steps ≤ bound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (load_steps (i := i) hh x) idsBound) grid) cache)
    (play_steps fill _ _ hh k _ _ _ (queries ids.value))) 12

theorem bound_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z)) :=
  let keys := (pq.mul (PolyBound.const 8)).add (PolyBound.const 2)
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  ((((keys.add ids).add (Varying.Meter.grid_poly pq ph)).add
    (Wide.Meter.prepare_poly pq ph pn)).add (play_poly pq ph pn)).add (PolyBound.const 12)

end Proofs.BeeKEM.Security.Live.Wide.Later.Meter
