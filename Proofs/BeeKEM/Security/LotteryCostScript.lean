module

public import Proofs.BeeKEM.Security.LotteryCostRetryMargin
public import Proofs.BeeKEM.Security.GeneralWideRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script

open Cost (Tick every every_true every_steps scanBound scan_poly)
open Cost.Exposed (AnswerTo)
open Cost.Pool (lookup_value lookup_steps)
open Meter.Actor (Code Tagged)

inductive Command (m q : Nat) where
  | guess (b : Bool)
  | create (u : User m)
  | add (u x : User m)
  | remove (u x : User m)
  | update (u : User m)
  | challenge (u : User m) (c : Fin (q+2))
  | compromise (u : User m)
  | reveal (u : User m) (c : Fin (q+2))
  | deliver (u : User m) (c : Fin (q+2)) (x : User m)

inductive Test (m n q : Nat) where
  | denied
  | created (u : User m)
  | announced (u : User m)
  | numbered (c : Fin (q+2))
  | delivered (c : Fin (q+2))
  | snapshot
  | retained
  | answered
  | bit (j : Fin n)
  | sameInitial (u x : User m)
  | sameTag (i j : Slot q)
  | tagInitial (i : Slot q) (u : User m)

structure Condition (m n q : Nat) where
  back : Fin (q+2)
  test : Test m n q
  expected : Bool

structure Branch (m q : Nat) where
  command : Command m q
  next : Fin (q+2)

structure Row (m n q : Nat) where
  guard : List (Condition m n q)
  short : guard.length ≤ q+2
  yes : Branch m q
  no : Branch m q

abbrev TableCode (m n q : Nat) := Vector (Row m n q) (q+2)
abbrev Tags (P : Suite) (q : Nat) := Option (Slot q → P.PK)
abbrev State (P : Suite) (m n q : Nat) :=
  Fin (q+2) × List (AnswerTo (User m) P n)

variable {P : Suite} {m n q : Nat}

def Command.move : Command m q → Bool ⊕ Request (User m)
  | .guess b => .inl b
  | .create u => .inr (.create u [])
  | .add u x => .inr (.add u x)
  | .remove u x => .inr (.remove u x)
  | .update u => .inr (.update u)
  | .challenge u c => .inr (.challenge u c.val)
  | .compromise u => .inr (.compromise u)
  | .reveal u c => .inr (.reveal u c.val)
  | .deliver u c x => .inr (.deliver u c.val x)

def Test.read (tags : Tags P q) :
    Test m n q → Option (AnswerTo (User m) P n) → Bool
  | .denied, some (.inl .denied) => true
  | .created u, some (.inl (.created x _)) => decide (u = x)
  | .announced u, some (.inl (.published _ e)) => decide (u = e.author)
  | .numbered c, some (.inl (.published j _)) => decide (c.val = j)
  | .delivered c, some (.inl (.delivered j)) => decide (c.val = j)
  | .snapshot, some (.inl (.snapshot _)) => true
  | .retained, some (.inl (.snapshot s)) => !s.held.isEmpty
  | .answered, some (.inr (some _)) => true
  | .bit j, some (.inr (some x)) => x j
  | .sameInitial u x, some (.inl (.ready I)) => decide (I u = I x)
  | .sameTag i j, _ => tags.elim false fun t ↦ decide (t i = t j)
  | .tagInitial i u, some (.inl (.ready I)) => tags.elim false fun t ↦ decide (t i = I u)
  | _, _ => false

variable (T : TableCode m n q) (tags : Tags P q) (s : State P m n q)

def accept (c : Condition m n q) : Tick Bool :=
  let y := Cost.Pool.lookup c.back.val s.2
  ⟨decide (c.test.read tags y.value = c.expected), y.steps + 14⟩

theorem accept_iff (c : Condition m n q) :
    (accept tags s c).value = true ↔ c.test.read tags s.2[c.back.val]? = c.expected := by
  simp only [accept, lookup_value, decide_eq_true_eq]

def acceptBound (q : Nat) := 2*(q+2)+14

theorem accept_steps (c : Condition m n q) :
    (accept tags s c).steps ≤ acceptBound q :=
  Nat.add_le_add_right ((lookup_steps _ _).trans (Nat.mul_le_mul_left 2 c.back.isLt)) 14

def next : Tick (Branch m q) :=
  let line := T.get s.1
  let ok := every line.guard (accept tags s)
  ⟨if ok.value then line.yes else line.no, ok.steps + 5⟩

def chosen : Branch m q :=
  let line := T.get s.1
  if line.guard.all (fun c ↦ decide (c.test.read tags s.2[c.back.val]? = c.expected))
    then line.yes else line.no

theorem next_value : (next T tags s).value = chosen T tags s := by
  simp only [next, chosen, every_true, accept_iff, List.all_eq_true, decide_eq_true_eq]

def bound (q : Nat) := scanBound (q+2) (acceptBound q) + 5 + 6

theorem next_steps : (next T tags s).steps ≤ scanBound (q+2) (acceptBound q) + 5 :=
  Nat.add_le_add_right (every_steps (T.get s.1).short (fun c _ ↦ accept_steps tags s c)) 5

def code : Code P m n (State P m n q) where
  boot y := ⟨(0,[y]), 3⟩
  move a :=
    let z := next T tags a
    ⟨z.value.command.move, z.steps + 6⟩
  resume a y :=
    let z := next T tags a
    ⟨(z.value.next,y::a.2), z.steps + 4⟩

def tagged (P : Suite) (T : TableCode m n q) : Tagged P m n q (State P m n q) :=
  fun ids ↦ ⟨code T (some ids), 2⟩

theorem within : (code T tags).Within (q+1) (bound q) := by
  apply Meter.Actor.within_of_steps
  · intro _
    change 3 ≤ bound q
    unfold bound
    omega
  · intro a
    exact Nat.add_le_add_right (next_steps T tags a) 6
  · intro a y
    exact Nat.add_le_add (next_steps T tags a) (by decide : 4 ≤ 6)

theorem fits (P : Suite) (T : TableCode m n q) : Meter.Actor.Fits (tagged P T) (bound q) := by
  intro ids
  refine ⟨?_,within T (some ids)⟩
  change 2 ≤ bound q
  unfold bound
  omega

theorem bound_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ bound (q z)) :=
  let two := PolyBound.const 2
  let n := pq.add two
  let guard := (two.mul n).add (PolyBound.const 14)
  ((scan_poly n guard).add (PolyBound.const 5)).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script
