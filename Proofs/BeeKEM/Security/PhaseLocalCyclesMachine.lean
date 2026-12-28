module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesQueue

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

inductive Cursor (P : Suite) (n m : Nat)
  | done (guess : Bool)
  | pending (head : Request (User m)) (rest : List (Request (User m)))
      (remaining : Nat) (trail : List (User m)) (history : Observe P n m)

def move : Cursor P n m → Tick (Bool ⊕ Request (User m))
  | .done b => ⟨.inl b,2⟩
  | .pending x _ _ _ _ => ⟨.inr x,3⟩

namespace Program

variable (A : Program P n m)

def choose (trail : List (User m)) (history : Observe P n m) : Nat → Tick (Cursor P n m)
  | 0 =>
    let choice := A.finish history
    ⟨.done choice.value,choice.steps+3⟩
  | d+1 =>
    let choice := A.select history
    let x := choice.value.val
    let cnt := A.counted x trail
    let rs := queue x (cnt.value+A.wait+1) A.wait
    ⟨.pending rs.value.1 rs.value.2 d (x :: trail) history,
      choice.steps+cnt.steps+rs.steps+11⟩

def load (trail : List (User m)) (history : Observe P n m) (d : Nat) :
    List (Request (User m)) → Tick (Cursor P n m)
  | [] => A.choose trail history d
  | x :: xs => ⟨.pending x xs d trail history,5⟩

def boot (y : Live.Wave.Response (User m) P n) : Tick (Cursor P n m) :=
  let first := A.opening
  let s := A.load [] [y] A.rounds first.value
  ⟨s.value,first.steps+s.steps+4⟩

def resume : Cursor P n m → Live.Wave.Response (User m) P n → Tick (Cursor P n m)
  | .done b, _ => ⟨.done b,2⟩
  | .pending _ xs d trail history, y =>
    let after := A.load trail (y :: history) d xs
    ⟨after.value,after.steps+5⟩

def machine : Actor.Code P m n (Cursor P n m) where
  boot := A.boot
  move := move
  resume := A.resume

def view : Cursor P n m → Strategy (User m) (Live.Wave.Response (User m) P n)
  | .done b => .stop b
  | .pending x xs d trail h =>
    perform (walk A.wait A.pick A.judge d (A.issued trail)) (x :: xs) h.reverse

theorem choose_value (trail : List (User m)) (h : Observe P n m) (d : Nat) :
    A.view (A.choose trail h d).value =
      walk A.wait A.pick A.judge d (A.issued trail) h.reverse := by
  cases d with
  | zero => simp [choose,view,walk,judge]
  | succ d =>
    simp only [choose,view,walk,pick,List.reverse_reverse,issued,counted_value,queue_value]

theorem load_value (trail : List (User m)) (h : Observe P n m) (d : Nat)
    (rs : List (Request (User m))) :
    A.view (A.load trail h d rs).value =
      perform (walk A.wait A.pick A.judge d (A.issued trail)) rs h.reverse := by
  cases rs with
  | nil => exact A.choose_value _ _ _
  | cons => rfl

theorem boot_value (y : Live.Wave.Response (User m) P n) :
    A.view (A.boot y).value = A.player y := by
  simp only [boot,load_value,opening_value,issued,List.reverse_singleton,player,adaptive]

theorem advance (s : Cursor P n m) :
    A.view s = match (move s).value with
      | .inl b => .stop b
      | .inr r => .ask r fun y ↦ A.view (A.resume s y).value := by
  cases s with
  | done => rfl
  | pending =>
    simp only [move,resume,load_value,List.reverse_cons]
    rfl

theorem machine_view (fuel : Nat) (s : Cursor P n m) (room : (A.view s).Within fuel) :
    A.machine.compile fuel s = A.view s := by
  induction fuel generalizing s with
  | zero =>
    rw [A.advance] at room ⊢
    simp only [Actor.compile,machine]
    cases eq : (move s).value with
    | inl => rfl
    | inr => rw [eq] at room; exact False.elim room
  | succ fuel ih =>
    rw [A.advance] at room ⊢
    simp only [Actor.compile,machine]
    cases eq : (move s).value with
    | inl => rfl
    | inr r =>
      rw [eq] at room
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ (room y))

theorem machine_player (room : A.budget ≤ q) : A.machine.player q = A.player := by
  funext y
  rw [Actor.player,A.machine_view]
  · exact A.boot_value _
  change (A.view (A.boot y).value).Within _
  rw [A.boot_value]
  exact (A.bound y).mono room

end Program

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
