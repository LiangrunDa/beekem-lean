module

public import Proofs.BeeKEM.Security.CommonPrefixStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Response (P : Suite) (n m : Nat) := Controller.Reply n (Reply (User m) P)
abbrev Continuation (P : Suite) (n m : Nat) := Strategy (User m) (Response P n m)

inductive Guide (P : Suite) (n m : Nat) (X : Type)
  | done (i : X)
  | ask (r : Request (User m)) (next : Response P n m → Guide P n m X)

abbrev Opening (P : Suite) (n m : Nat) (X : Type) := Initial P m → Guide P n m X

namespace Guide

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def append (B : X → Continuation P n m) : Guide P n m X → Continuation P n m
  | .done i => B i
  | .ask r next => .ask r fun y ↦ append B (next y)

def visit (j : Nat) (s : Public.State (User m) P) : Guide P n m X → X
  | .done i => i
  | .ask r next =>
    let a := actual D f x t w k j s r
    visit (j+r.cost) a.1 (next a.2)

theorem append_eq (B : X → Continuation P n m) (j : Nat) (s : Public.State (User m) P)
    (save : Transcript (User m) → Transcript (User m)) (T : Guide P n m X) :
    let out := fun p : Public.Root (User m) P ↦ f x p.op (D.rootOutput x p)
    let run := fun b ↦ (((D.publicInputs x).script k s j save (append b T)).fill out).eval
      (Controller.schedule w t)
    run B = run (fun _ ↦ B (visit D f x t w k j s T)) := by
  induction T generalizing j s save with
  | done => rfl
  | ask r next ih =>
    dsimp only
    rw [append, append, Public.Inputs.script, Public.Inputs.script]
    dsimp only
    rw [Public.reading_eval, Public.reading_eval]
    exact ih _ _ _ _

end Guide

variable (F : Opening P n m X) (B : X → Continuation P n m)

def play : Player P n m
  | .inl (.ready a) => Guide.append B (F a)
  | _ => .stop false

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def selected : X :=
  Guide.visit D f x t w k 0 (none,∅) (F (D.initial x))

theorem play_eq :
    Public.visible ((D.derived f).game.run (play F B) k w (x,t)) =
      Public.visible ((D.derived f).game.run
        (play F (fun _ ↦ B (selected F D f x t w k))) k w (x,t)) := by
  rw [D.derived_tree, D.derived_tree]
  exact Guide.append_eq D f x t w k B 0 (none,∅) id (F (D.initial x))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
