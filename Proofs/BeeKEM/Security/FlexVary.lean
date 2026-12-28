module

public import Proofs.BeeKEM.Security.FlexVaryRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying.Meter

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open Cost.Path (table_value table_steps)
open Wide.Meter (Cache Handler prepare prepare_row prepare_steps prepareBound prepare_poly)
open Derived.Meter (register register_value register_steps)
open IdealSecret

variable {P : Suite} {n m q h : Nat} {T : Type}
    (C : Cache P m q h) (hh : 0 < h) (k : Nat)

def reply (cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)
    (r : Request (User m)) (a : Public.Frame (User m) P) : AnswerTo (User m) P n :=
  match a.reply with
  | .inl x => .inl x
  | .inr none => .inr none
  | .inr (some p) =>
    let x := if r.cost = 1 ∧ p.op - 1 < cut then t (p.op - 1) else value p
    .inr (some x)

theorem reading (cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)
    (r : Request (User m)) (j : Nat) (a : Public.Frame (User m) P)
    (go : AnswerTo (User m) P n → Public.Program (User m) P n T) :
    ((Public.reading r j a go).fill value).eval (ReadTree.cut cut t) =
      ((go (reply cut t value r a)).fill value).eval (ReadTree.cut cut t) := by
  cases hv : a.reply with
  | inl x => simp [Public.reading, reply, hv]
  | inr root =>
    cases root with
    | none => simp [Public.reading, reply, hv]
    | some p =>
      cases r <;> simp [Public.reading, reply, hv, Public.Program.fill, Request.cost,
        ReadTree.eval, ReadTree.cut]

def fullMode (cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n) :
    Handler P n m :=
  fun _ r a ↦ some (true, reply cut t value r a)

theorem walk_full (cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)
    (s : Public.State (User m) P) (a : Strategy (User m) (AnswerTo (User m) P n))
    (j : Nat) (save : Transcript (User m) → T) :
    (walk C hh k (fullMode cut t value) true s a).value.map save =
      some ((((clip (C.inputs hh)).script k s j save a).fill value).eval (ReadTree.cut cut t)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [walk, Public.Inputs.script]
    simp only [plain_value, fullMode, Option.map_map, reading]
    exact ih _ _ _ _

variable (A : Derived.Tagged P n m q) (enc : P.DK → Bits n) (pad : Bits n)

def mode (hh : 0 < h) (enc : P.DK → Bits n) (pad : Bits n) (a : Grid P q h)
    (t : Position.Prefix (Bits n) (q+1)) (b : Bool) : Handler P n m :=
  fullMode (if b then 0 else q+1) (Position.extend t pad) (FlexEnd.value hh enc a)

theorem play_full (ids : Slot q → P.PK) (a : Grid P q h)
    (t : Position.Prefix (Bits n) (q+1)) (b : Bool) :
    (play C hh k (mode hh enc pad a t b) true (A ids)).value =
      evaluate hh k A enc pad (C.inputs hh) ids a t b := by
  have eq := walk_full C hh k (if b then 0 else q+1) (Position.extend t pad)
    (FlexEnd.value hh enc a) (none, ∅) (A ids (.inl (.ready (clip (C.inputs hh)).initial))) 0 id
  simp only [Option.map_id, id_eq] at eq
  simp only [play, mode, eq]
  rfl

variable (fill : P.SK) (i : Slot q) (ps : Index m q h → P.PK) (w : Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → P.DK)

def grids (i : Slot q) (x : Draw P m q h) (a : Grid P q h) (d : Fin h → P.DK) :
    Tick (Grid P q h) :=
  let cache := Cost.Path.table fun j : Slot q ↦ Cost.Path.table fun l : Fin h ↦
    ⟨if j = i then d l else if j.val < i.val then a j l else raw x j l, 8⟩
  ⟨cache.value, cache.steps + (q+1)*h⟩

theorem grids_value (x : Draw P m q h) (a : Grid P q h) :
    (grids i x a d).value = blend x a i d := by
  simp only [grids, table_value]
  funext j l
  by_cases eq : j = i
  · simp [eq, blend]
  · simp only [ite_eq_right eq, blend, Function.update_of_ne eq, matrix]
    split <;> rfl

def gridBound (q h : Nat) := (q+1) * (h*11+2+3) + 2 + (q+1)*h

theorem grids_steps (x : Draw P m q h) (a : Grid P q h) :
    (grids i x a d).steps ≤ gridBound q h :=
  Nat.add_le_add_right (table_steps (p := h*11+2) (fun _ ↦
    table_steps (p := 8) fun _ ↦ le_rfl)) _

def row (b : Bool) : Tick Bool :=
  let ids := register i w.1.1.1 aux
  let vals := grids i w.1.1.1 w.2 d
  let setup := prepare fill i ps w.1.1.1 vs false
  let f := mode hh enc pad vals.value w.1.1.2 b
  let result := play setup.value hh k f true (A ids.value)
  ⟨result.value, ids.steps + vals.steps + setup.steps + result.steps + 12⟩

theorem row_value (b : Bool) :
    (row hh k A enc pad fill i ps w aux vs d b).value =
      (programs hh fill k A enc pad i b).observe ps w aux vs d := by
  simp only [row, register_value, grids_value, play_full, prepare_row]
  rfl

def code (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n) : Flex.Machine.Code (programs hh fill k A enc pad) :=
  fun j b ↦ {
    run := fun pool s a v z ↦ row hh k A enc pad fill j pool s a v z b
    correct := fun pool s a v z ↦ row_value hh k A enc pad fill j pool s a v z b }

def bound (q h N : Nat) :=
  ((q+1)*6+2) + gridBound q h + prepareBound q h N + playBound q h N + 12

theorem limit (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    Flex.Machine.Limited (code hh fill k A enc pad) (bound q h (count m q h)) := by
  intro j b pool s a v z
  let f : Handler P n m := mode hh enc pad (grids j s.1.1.1 s.2 z).value s.1.1.2 b
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (register_steps j s.1.1.1 a)
      (grids_steps j z s.1.1.1 s.2)) (prepare_steps fill j pool s.1.1.1 v false))
    (play_steps _ hh k f true (queries (register j s.1.1.1 a).value))) 12

theorem grid_poly {q h : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ gridBound (q z) (h z)) :=
  let r := pq.add (PolyBound.const 1)
  let cell := ((ph.mul (PolyBound.const 11)).add (PolyBound.const 2)).add (PolyBound.const 3)
  ((r.mul cell).add (PolyBound.const 2)).add (r.mul ph)

theorem bound_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z)) :=
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  (((ids.add (grid_poly pq ph)).add (prepare_poly pq ph pn)).add (play_poly pq ph pn)).add
    (PolyBound.const 12)

end Proofs.BeeKEM.Security.Live.Wide.Varying.Meter
