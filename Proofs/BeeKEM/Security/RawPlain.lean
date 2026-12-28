module

public import Proofs.BeeKEM.Security.RawPlainRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Wide.Meter (Cache prepare prepare_row prepare_steps prepareBound prepare_poly)
open Later.Meter (load load_value load_steps fromSide fromSide_steps fromSide_value)
open Varying.Meter (gridBound grid_poly)
open IdealSecret

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK)
    (k : Nat) (A : Player P n m) (pad : Bits n) (i j : Slot q) (x : Draw P m q h)
    (p : Position.Prefix (Bits n) (q+1)) (b : Bool) (ps : Index m q h → P.PK)
    (w : Reserve P n m q h) (vs : Fin h → Version P) (d : Fin h → Bits n)

def grids (e : P.SK ↪ Bits n) (i : Slot q) (x : Draw P m q h) (a : Grid n q h)
    (d : Fin h → Bits n) : Tick (Grid n q h) :=
  let cache := Cost.Path.table fun j : Slot q ↦ Cost.Path.table fun l : Fin h ↦
    ⟨if j = i then d l else if j.val < i.val then a j l else raw e x j l, 8⟩
  ⟨cache.value, cache.steps + (q+1)*h⟩

theorem grids_value (a : Grid n q h) : (grids e i x a d).value = blend e x a i d := by
  simp only [grids, table_value]
  funext j l
  by_cases eq : j = i
  · simp [eq, blend]
  · simp only [ite_eq_right eq, blend, Function.update_of_ne eq, matrix]
    split <;> rfl

theorem grids_steps (a : Grid n q h) : (grids e i x a d).steps ≤ gridBound q h :=
  Nat.add_le_add_right (table_steps (p := h*11+2) (fun _ ↦
    table_steps (p := 8) fun _ ↦ le_rfl)) _

theorem independent_grid (a : Grid n q h) :
    (grids e i x a (a i)).value = matrix e x a (i.val+1) := by
  rw [grids_value]
  funext j
  by_cases eq : j = i
  · simp [blend, eq, matrix]
  · simp only [blend, Function.update_of_ne eq, matrix]
    have ne := mt Fin.ext eq
    split_ifs <;> first | rfl | omega

def drive (a : Tick (Grid n q h)) (c : Tick (Cache P m q h)) : Tick Bool :=
  let keys := load hh i x
  let z := play fill keys.value c.value hh k (FlexEnd.At.cut i b) (Position.extend p pad)
    (read hh pad a.value) A
  ⟨z.value, keys.steps + a.steps + c.steps + z.steps + 12⟩

theorem drive_value (a : Tick (Grid n q h)) (c : Tick (Cache P m q h)) :
    (drive hh fill k A pad i x p b a c).value =
      execute hh fill k A pad i (Later.book hh i x) (c.value.inputs hh) a.value p b := by
  simp only [drive, load_value, play_value]
  rfl

def bound (q h N : Nat) := q * 8 + 2 + gridBound q h + prepareBound q h N + playBound q h N + 12

theorem drive_steps (queries : Game.QueryBound A (q+1)) {a : Tick (Grid n q h)}
    {c : Tick (Cache P m q h)} (grid : a.steps ≤ gridBound q h)
    (cache : c.steps ≤ prepareBound q h (count m q h)) :
    (drive hh fill k A pad i x p b a c).steps ≤ bound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (load_steps (i := i) hh x) grid) cache)
    (play_steps fill _ _ hh k _ _ _ queries)) 12

theorem bound_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z)) :=
  let keys := (pq.mul (PolyBound.const 8)).add (PolyBound.const 2)
  (((keys.add (grid_poly pq ph)).add (prepare_poly pq ph pn)).add
    (play_poly pq ph pn)).add (PolyBound.const 12)

def row : Tick Bool :=
  let x := w.1.1.1
  if j ≤ i then
    drive hh fill k A pad i x w.1.1.2 b (grids e j x w.2 d) (prepare fill j ps x vs false)
  else
    drive hh fill k A pad i x w.1.1.2 b (grids e i x w.2 (w.2 i)) (fromSide fill i x)

theorem row_value :
    (row hh e fill k A pad i j b ps w vs d).value =
      (programs hh e fill k A pad i j b).observe ps w vs d := by
  simp only [row, programs]
  split
  · rw [drive_value, grids_value, prepare_row]
    rfl
  · rw [drive_value, independent_grid, fromSide_value]
    rfl

def code : Raw.Machine.GridCode (programs (q := q) hh e fill k A pad) :=
  fun target line branch ↦ {
    run := row hh e fill k A pad target line branch
    correct := row_value hh e fill k A pad target line branch }

theorem limited (queries : Game.QueryBound A (q+1)) :
    Raw.Machine.Limited (code hh e fill k A pad i) (bound q h (count m q h)) := by
  intro line branch pool s v z
  change (row hh e fill k A pad i line branch pool s v z).steps ≤ _
  simp only [row]
  split
  · exact drive_steps hh fill k A pad i _ _ _ queries
      (grids_steps e line _ z _) (prepare_steps fill line pool _ v false)
  · exact drive_steps hh fill k A pad i _ _ _ queries
      (grids_steps e i _ _ _) (fromSide_steps fill i _)

theorem compile_limit (queries : Game.QueryBound A (q+1)) :
    Raw.Machine.Limited (Raw.Machine.decode (code (q := q) hh e fill k A pad))
      (bound q h (count m q h)+5) :=
  Raw.Machine.decode_steps (fun target ↦ limited hh e fill k A pad target queries)

end Proofs.BeeKEM.Security.Live.Wide.Plain.Meter
