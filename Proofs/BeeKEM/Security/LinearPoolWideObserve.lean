module

public import Proofs.BeeKEM.Security.LinearPoolWideRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Meter

open Cost.Exposed (AnswerTo)
open IdealSecret

variable {P : Suite} {n m q h : Nat} {T : Type}
    (C : Cache P m q h) (hh : 0 < h) (k : Nat)
    (A : Player P n m)

def reply (cut : Nat) (t : Nat → Bits n) (roots : Slot q → Bits n) (r : Request (User m))
    (a : Public.Frame (User m) P) : AnswerTo (User m) P n :=
  match a.reply with
  | .inl x => .inl x
  | .inr none => .inr none
  | .inr (some p) =>
    let x := if r.cost = 1 ∧ p.op - 1 < cut then t (p.op - 1) else outputs roots p
    .inr (some x)

theorem reading (cut : Nat) (t : Nat → Bits n) (roots : Slot q → Bits n)
    (r : Request (User m)) (j : Nat) (a : Public.Frame (User m) P)
    (go : AnswerTo (User m) P n → Public.Program (User m) P n T) :
    ((Public.reading r j a go).fill (outputs roots)).eval (ReadTree.cut cut t) =
      ((go (reply cut t roots r a)).fill (outputs roots)).eval (ReadTree.cut cut t) := by
  cases hv : a.reply with
  | inl x => simp [Public.reading, reply, hv]
  | inr root =>
    cases root with
    | none => simp [Public.reading, reply, hv]
    | some p =>
      cases r <;> simp [Public.reading, reply, hv, Public.Program.fill, Request.cost,
        ReadTree.eval, ReadTree.cut]

def fullMode (cut : Nat) (t : Nat → Bits n) (roots : Slot q → Bits n) : Handler P n m :=
  fun _ r a ↦ some (true, reply cut t roots r a)

theorem walk_full (cut : Nat) (t : Nat → Bits n) (roots : Slot q → Bits n)
    (s : Public.State (User m) P) (a : Strategy (User m) (AnswerTo (User m) P n))
    (j : Nat) (save : Transcript (User m) → T) :
    (walk C hh k (fullMode cut t roots) true s a).value.map save =
      some ((((C.inputs hh).script k s j save a).fill (outputs roots)).eval (ReadTree.cut cut t)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [walk, Public.Inputs.script]
    simp only [plain_value, fullMode, Option.map_map, reading]
    exact ih _ _ _ _

theorem walk_single (i : Nat) (t : Nat → Bits n) (pad z : Bits n)
    (read : Public.Root (User m) P → Bits n)
    (sent : Bool) (s : Public.State (User m) P)
    (a : Strategy (User m) (AnswerTo (User m) P n)) :
    (walk C hh k (Public.move i t pad z read) sent s a).value =
      (C.inputs hh).execute k i t pad z read sent s a := by
  induction a generalizing sent s with
  | stop => rfl
  | ask r next ih =>
    simp only [walk, Public.Inputs.execute, plain_value]
    cases Public.move i t pad z read sent r ((C.inputs hh).plain k s r) with
    | none => rfl
    | some y => simp only [Option.bind_some, ih]

variable (t : Position.Prefix (Bits n) (q+1)) (pad z : Bits n) (roots : Slot q → Bits n)

theorem play_full (b : Bool) :
    (play C hh k (fullMode (if b then 0 else q+1) (Position.extend t pad) roots)
      true A).value = total k A (C.inputs hh) t pad roots b := by
  have eq := walk_full C hh k (if b then 0 else q+1) (Position.extend t pad) roots (none, ∅)
    (A (.inl (.ready (C.inputs hh).initial))) 0 id
  simp only [Option.map_id, id_eq] at eq
  simp only [play, eq]
  rfl

def singleMode (i : Slot q) : Handler P n m :=
  Public.move i.val (Position.extend t pad) pad z (Public.offTarget i.val pad
    (fun p _ ↦ if Repeated.slot q p.op = i then pad else roots (Repeated.slot q p.op)))

theorem play_single (i : Slot q) :
    (play C hh k (singleMode t pad z roots i) false A).value =
      score k A (C.inputs hh) i t pad z roots := by
  have post (v : Option (Transcript (User m))) :
      (Cost.Selected.post k v).value = judge k v := by cases v <;> rfl
  simp only [play, singleMode, walk_single, post, score, Public.Inputs.select]

end Proofs.BeeKEM.Security.Live.Wide.Meter
