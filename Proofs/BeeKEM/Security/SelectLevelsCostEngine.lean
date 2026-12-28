module

public import Proofs.BeeKEM.Security.SelectLevelsCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Wide.Meter (Cache)
open Select.Meter (load load_value load_steps loadBound load_poly)
open Select.Meter.Actor (Tagged select)
open Select.Common.Compile (Checker)
open IdealSecret

variable {P : Suite} {σ : Type} {m q n h u p : Nat}

section Grid

variable (g : MapKey P n) (M : Profile m q) (j : Slot q) (x : Draw P m q h)
    (a : Plain.Grid n q h) (tag : P.PK) (d : Fin h → Bits n)

def grids : Tick (Plain.Grid n q h) :=
  let cache := Cost.Path.table fun s : Slot q ↦ Cost.Path.table fun l : Fin h ↦
    ⟨if s = j then (if l.val < M.keep j then d l else g tag (x.1 (focus j l)).2) else
      if s.val < j.val ∧ l.val < M.keep s then a s l else raw g x s l, 18⟩
  ⟨cache.value, cache.steps + (q+1)*h⟩

theorem grids_value : (grids g M j x a tag d).value = blend g M x a j tag d := by
  simp only [grids, table_value]
  funext s l
  by_cases eq : s = j
  · simp [eq, blend]
  · simp only [ite_eq_right eq, blend, Function.update_of_ne eq, matrix]

def gridBound (q h : Nat) := (q+1)*(h*21+2+3)+2+(q+1)*h

theorem grids_steps : (grids g M j x a tag d).steps ≤ gridBound q h :=
  Nat.add_le_add_right (table_steps (p := h*21+2) (fun _ ↦
    table_steps (p := 18) fun _ ↦ le_rfl)) _

theorem independent_grid :
    (grids g M j x a (Derived.tags x j) (raw g x j)).value = matrix g M x a j.val := by
  rw [grids_value]
  funext s l
  by_cases eq : s = j
  · simp [blend, eq, matrix, raw]
  · simp only [blend, Function.update_of_ne eq]

theorem grid_poly {q h : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ gridBound (q z) (h z)) :=
  let s := pq.add (PolyBound.const 1)
  let line := ((ph.mul (PolyBound.const 21)).add (PolyBound.const 2)).add (PolyBound.const 3)
  ((s.mul line).add (PolyBound.const 2)).add (s.mul ph)

end Grid

variable (M : Profile m q) {test : Transcript (User m) → Bool} (d : Checker test)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (A : Tagged P m n q σ)
    (pad : Bits n) (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (a : Fin h → Bits n)

def trace (tab : Table P m q h) (bk : Book P) (I : Public.Inputs (User m) P)
    (B : Player P n m) (grid : Plain.Grid n q h) : Transcript (User m) :=
  let T := (expose fill bk (Plain.clip q h I)).tree
    (Gate.player (check M tab) (Screen.player (known bk) B)) k
  (T.fill (Plain.read hh pad grid)).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad))

def drive (ids : Tick (Slot q → P.PK)) (bits : Tick (Plain.Grid n q h)) (c : Tick (Cache P m q h)) :
    Tick Bool :=
  let keys := load M.leaves w.1.1.1
  let player := A ids.value
  let z := play d M fill keys.value w.1.1.1 c.value hh k (FlexEnd.At.cut i b)
    (Position.extend w.1.1.2 pad) (Plain.read hh pad bits.value) player.value
  ⟨z.value, keys.steps + ids.steps + bits.steps + c.steps + player.steps + z.steps + 12⟩

theorem drive_value (ids : Tick (Slot q → P.PK)) (bits : Tick (Plain.Grid n q h))
    (c : Tick (Cache P m q h)) :
    (drive M d hh fill k A pad i b w ids bits c).value =
      test (trace M hh fill k pad i b w c.value.book (book M.leaves w.1.1.1)
        (publicInputs M hh w.1.1.1 c.value) (select A ids.value) bits.value) := by
  simp only [drive, load_value, play_value]
  rfl

def driveBound (q h N p u : Nat) :=
  loadBound N + ((q+1)*6+2) + gridBound q h + prepareBound q h N +
    u + bound q h N p u + 12

theorem drive_steps (limit : d.Within q p) (price : Select.Meter.Actor.Fits A u)
    {ids : Tick (Slot q → P.PK)} {bits : Tick (Plain.Grid n q h)} {c : Tick (Cache P m q h)}
    (idBound : ids.steps ≤ (q+1)*6+2) (grid : bits.steps ≤ gridBound q h)
    (cache : c.steps ≤ prepareBound q h (count m q h)) :
    (drive M d hh fill k A pad i b w ids bits c).steps ≤ driveBound q h (count m q h) p u := by
  have cap : (load M.leaves w.1.1.1).value.length ≤ count m q h := by
    rw [load_value]
    exact book_length _ _
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add _ (play_steps d M fill _ w.1.1.1 _ hh k _ _ _ _ cap limit (price ids.value).2)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (load_steps M.leaves w.1.1.1) idBound) grid) cache)
    (price ids.value).1

theorem drive_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ driveBound (q z) (h z) (N z) (p z) (u z)) :=
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let run := (((((load_poly pn).add ids).add (grid_poly pq ph)).add
    (prepare_poly pq ph pn)).add pu).add (bound_poly pq ph pn pp pu)
  run.add (PolyBound.const 12)

def perform : Tick Bool :=
  let x := w.1.1.1
  drive M d hh fill k A pad i b w (Derived.Meter.register j x aux)
    (grids g M j x w.2 aux a) (prepare M fill j pool x vs)

theorem perform_value :
    (perform M d hh g fill k A pad i j b pool w aux vs a).value =
      let x := w.1.1.1
      test (trace M hh fill k pad i b w (rebuild M j x pool vs) (book M.leaves x)
        (render M hh fill j pool x vs) (select A (Function.update (Derived.tags x) j aux))
        (blend g M x w.2 j aux a)) := by
  rw [perform, drive_value, prepare_book, prepare_value, Derived.Meter.register_value, grids_value]

theorem perform_steps (limit : d.Within q p) (price : Select.Meter.Actor.Fits A u) :
    (perform M d hh g fill k A pad i j b pool w aux vs a).steps ≤
      driveBound q h (count m q h) p u :=
  drive_steps M d hh fill k A pad i b w limit price (Derived.Meter.register_steps _ _ _)
    (grids_steps g M j _ w.2 aux a) (prepare_steps M fill j pool _ vs)

def independent : Tick Bool :=
  let x := w.1.1.1
  drive M d hh fill k A pad i b w (Derived.Meter.register j x (Derived.tags x j))
    (grids g M j x w.2 (Derived.tags x j) (raw g x j)) (fromSide M fill x j.val)

theorem independent_value :
    (independent M d hh g fill k A pad i j b w).value =
      let x := w.1.1.1
      test (trace M hh fill k pad i b w (table x) (book M.leaves x) (stage M hh fill x j.val)
        (select A (Derived.tags x)) (matrix g M x w.2 j.val)) := by
  rw [independent, drive_value, fromSide_book, fromSide_value, Derived.Meter.register_value,
    Function.update_eq_self, independent_grid]

theorem independent_steps (limit : d.Within q p) (price : Select.Meter.Actor.Fits A u) :
    (independent M d hh g fill k A pad i j b w).steps ≤ driveBound q h (count m q h) p u :=
  drive_steps M d hh fill k A pad i b w limit price (Derived.Meter.register_steps _ _ _)
    (grids_steps g M j _ w.2 _ _) (fromSide_steps M fill _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
