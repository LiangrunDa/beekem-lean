module

public import Proofs.BeeKEM.Security.SelectCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Wide.Meter (Cache)
open IdealSecret

variable {P : Suite} {n m q h L p : Nat}

section Grid

variable (g : MapKey P n) (M : Mask m q) (j : Slot q) (x : Draw P m q h)
    (a : Plain.Grid n q h) (d : Fin h → Bits n)

def grids : Tick (Plain.Grid n q h) :=
  let cache := Cost.Path.table fun s : Slot q ↦ Cost.Path.table fun l : Fin h ↦
    ⟨if s = j then d l else
      if s.val < j.val ∧ M.row s = true then a s l else raw g x s l, 14⟩
  ⟨cache.value, cache.steps + (q+1)*h⟩

theorem grids_value : (grids g M j x a d).value = blend g M x a j d := by
  simp only [grids, table_value]
  funext s l
  by_cases eq : s = j
  · simp [eq, blend]
  · simp only [ite_eq_right eq, blend, Function.update_of_ne eq, matrix]
    split <;> rfl

def gridBound (q h : Nat) := (q+1)*(h*17+2+3)+2+(q+1)*h

theorem grids_steps : (grids g M j x a d).steps ≤ gridBound q h :=
  Nat.add_le_add_right (table_steps (p := h*17+2) (fun _ ↦
    table_steps (p := 14) fun _ ↦ le_rfl)) _

theorem independent_grid :
    (grids g M j x a (raw g x j)).value = matrix g M x a j.val := by
  rw [grids_value]
  funext s
  by_cases eq : s = j
  · simp [blend, eq, matrix]
  · simp only [blend, Function.update_of_ne eq]

theorem grid_poly {q h : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ gridBound (q z) (h z)) :=
  let s := pq.add (PolyBound.const 1)
  let line := ((ph.mul (PolyBound.const 17)).add (PolyBound.const 2)).add (PolyBound.const 3)
  ((s.mul line).add (PolyBound.const 2)).add (s.mul ph)

end Grid

variable (F : Plan m q L) (cls : Classifier F.part) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q) (pad : Bits n)
    (i : Slot q) (r : Fin L) (j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

def drive (ids : Tick (Slot q → P.PK)) (a : Tick (Plain.Grid n q h)) (c : Tick (Cache P m q h)) :
    Tick Bool :=
  let M := F.mask i r
  let keys := load M w.1.1.1
  let z := play M fill keys.value c.value hh k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad)
    (Plain.read hh pad a.value) cls i r (A ids.value)
  ⟨z.value, keys.steps + ids.steps + a.steps + c.steps + z.steps + 12⟩

theorem drive_value (ids : Tick (Slot q → P.PK)) (a : Tick (Plain.Grid n q h))
    (c : Tick (Cache P m q h)) :
    (drive F cls hh fill k A pad i r b w ids a c).value =
      execute F hh fill k pad i r c.value.book (book (F.mask i r) w.1.1.1)
        (publicInputs (F.mask i r) hh c.value) (A ids.value) a.value w.1.1.2 b := by
  simp only [drive, load_value, play_value]
  rfl

def driveBound (q h N p : Nat) := loadBound N + ((q+1)*6+2) + gridBound q h +
  prepareBound q h N + playBound q h N p + 12

theorem drive_steps (limit : cls.Within p) (queries : ∀ t, Game.QueryBound (A t) (q+1))
    {ids : Tick (Slot q → P.PK)} {a : Tick (Plain.Grid n q h)} {c : Tick (Cache P m q h)}
    (idBound : ids.steps ≤ (q+1)*6+2) (grid : a.steps ≤ gridBound q h)
    (cache : c.steps ≤ prepareBound q h (count m q h)) :
    (drive F cls hh fill k A pad i r b w ids a c).steps ≤ driveBound q h (count m q h) p := by
  have cap : (load (F.mask i r) w.1.1.1).value.length ≤ count m q h := by
    rw [load_value]
    exact book_length _ _
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (load_steps (F.mask i r) w.1.1.1) idBound) grid) cache)
    (play_steps _ fill _ _ hh k _ _ _ cls i r cap limit (queries ids.value))) 12

def perform : Tick Bool :=
  let x := w.1.1.1
  let M := F.mask i r
  let run := if M.row j then
      drive F cls hh fill k A pad i r b w (Derived.Meter.register j x aux)
        (grids g M j x w.2 d) (prepare M fill j pool x vs)
    else
      drive F cls hh fill k A pad i r b w (Derived.Meter.register j x (Derived.tags x j))
        (grids g M j x w.2 (raw g x j)) (fromSide M fill x j.val)
  ⟨run.value, run.steps + 6⟩

theorem perform_value :
    (perform F cls hh g fill k A pad i r j b pool w aux vs d).value =
      if (F.mask i r).row j then observe F hh g fill k pad i r j b pool w
        (A (Function.update (Derived.tags w.1.1.1) j aux)) vs d
      else full F hh g fill k A pad i r j.val b w := by
  simp only [perform]
  split
  · rw [drive_value, prepare_book, prepare_value, Derived.Meter.register_value, grids_value]
    rfl
  · rw [drive_value, fromSide_book, fromSide_value, Derived.Meter.register_value,
      Function.update_eq_self, independent_grid]
    rfl

def bound (q h N p : Nat) := driveBound q h N p + 6

theorem perform_steps (limit : cls.Within p) (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    (perform F cls hh g fill k A pad i r j b pool w aux vs d).steps ≤ bound q h (count m q h) p := by
  simp only [perform]
  apply Nat.add_le_add_right _ 6
  split
  · exact drive_steps F cls hh fill k A pad i r b w limit queries (Derived.Meter.register_steps _ _ _)
      (grids_steps g _ j _ w.2 d) (prepare_steps _ fill j pool _ vs)
  · exact drive_steps F cls hh fill k A pad i r b w limit queries (Derived.Meter.register_steps _ _ _)
      (grids_steps g _ j _ w.2 _) (fromSide_steps _ fill _ _)

theorem bound_poly {q h N p : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z) (p z)) :=
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let run := ((((load_poly pn).add ids).add (grid_poly pq ph)).add
    (prepare_poly pq ph pn)).add (play_poly pq ph pn pp)
  (run.add (PolyBound.const 12)).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
