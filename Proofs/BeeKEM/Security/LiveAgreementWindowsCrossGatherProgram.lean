module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherBook
public import Proofs.BeeKEM.Security.LiveBroadcastDynamic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

abbrev Answer (P : Suite) (n m : Nat) := Live.Wave.Response (User m) P n
abbrev Queue (m : Nat) := List (Request (User m))

structure Decisions (P : Suite) (n m : Nat) (σ : Type) where
  init : Answer P n m → Tick σ
  read : σ → Answer P n m → Tick σ
  extend : σ → Tick Bool
  guess : σ → Tick Bool

structure Decisions.Fits (D : Decisions P n m σ) (u : Nat) : Prop where
  init : ∀ y, (D.init y).steps ≤ u
  read : ∀ s y, (D.read s y).steps ≤ u
  extend : ∀ s, (D.extend s).steps ≤ u
  guess : ∀ s, (D.guess s).steps ≤ u

def rounds (r : Nat) (more : Bool) := if more then r+1 else r

def finish (a : User m) (xs : List (User m)) (r : Nat) :=
  Broadcast.moves r (a :: xs) ++ Broadcast.expose (a :: xs)

structure Text (m : Nat) where
  initial : Queue m
  basic : Queue m
  longer : Queue m

def text (a : User m) (xs : List (User m)) (r : Nat) : Text m :=
  ⟨start a xs,finish a xs r,finish a xs (r+1)⟩

def Text.next (T : Text m) (more : Bool) := if more then T.longer else T.basic

theorem next (a : User m) (xs : List (User m)) (r : Nat) (more : Bool) :
    (text a xs r).next more = finish a xs (rounds r more) := by
  cases more <;> rfl

structure Cursor (m : Nat) (σ : Type) where
  todo : Queue m
  first : Bool
  state : σ

variable (D : Decisions P n m σ) (T : Text m)

def resume (c : Cursor m σ) (y : Answer P n m) : Tick (Cursor m σ) :=
  let v := D.read c.state y
  let rest := c.todo.tail
  if c.first && rest.isEmpty then
    let extra := D.extend v.value
    ⟨⟨T.next extra.value,false,v.value⟩,v.steps+extra.steps+12⟩
  else
    ⟨⟨rest,c.first,v.value⟩,v.steps+8⟩

def machine : Actor.Code P m n (Cursor m σ) where
  boot y :=
    let s := D.init y
    ⟨⟨T.initial,true,s.value⟩,s.steps+4⟩
  move c :=
    match c.todo with
    | r :: _ => ⟨.inr r,4⟩
    | [] =>
      let b := D.guess c.state
      ⟨.inl b.value,b.steps+4⟩
  resume := resume D T

def price (u : Nat) := u+u+12

theorem within (ok : D.Fits u) (d : Nat) :
    (machine D T).Within d (price u) := by
  apply Actor.within_of_steps
  · intro y
    have h := ok.init y
    simp only [machine,price]
    omega
  · rintro ⟨_ | ⟨x,xs⟩,b,s⟩ <;> have h := ok.guess s <;> simp only [machine,price] <;> omega
  intro c y
  have read := ok.read c.state y
  have more := ok.extend (D.read c.state y).value
  simp only [machine,price,resume]
  split <;> dsimp only <;> omega

def copy : Queue m → Tick (Queue m)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let rest := copy xs
    ⟨x :: rest.value,rest.steps+6⟩

theorem copied (xs : Queue m) : (copy xs).value = xs ∧ (copy xs).steps = 6*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [copy,ih.1,ih.2,List.length_cons,Nat.mul_add,Nat.mul_one,true_and]

def load : Tick (Actor.Code P m n (Cursor m σ)) :=
  let a := copy T.initial
  let b := copy T.basic
  let c := copy T.longer
  ⟨machine D ⟨a.value,b.value,c.value⟩,a.steps+b.steps+c.steps+6⟩

theorem loaded : (load D T).value = machine D T := by
  simp only [load,(copied _).1]

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
