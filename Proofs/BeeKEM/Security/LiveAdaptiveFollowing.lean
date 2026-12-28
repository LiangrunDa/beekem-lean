module

public import Proofs.BeeKEM.Security.LiveAdaptiveReport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat}

def previous (hs : List (Response U P n)) : Option (Bits n) :=
  match hs.reverse with
  | _ :: .inr val :: _ => val
  | _ => none

variable [DecidableEq U] (a : U) (test : U → Nat → Bits n → Bool)
    (turns : List (Response U P n) → Fin (h+1)) (guess : Round.Judge U P n)

def following : Decisions U P n h where
  lock u := decide (u = a)
  read u c hs := (previous hs).any (test u c)
  rotations := turns
  guess := guess

def second (b : U) (e : Nat) (ask : Bool) : Query U :=
  if ask then .challenge b 1 (e+1) else .reveal b 1

def firstLog (a b : U) (e : Nat) (ask : Bool) : List (Query U) :=
  [.update a e, .challenge a (e+1) e, .update b (e+1), second b e ask]

def firstReplies (I : Public.Inputs U P) (a b : U) (g : Public.Group U P) (e : Nat)
    (y z : Bits n) : List (Response U P n) :=
  [.inl (.published (e+1) (Round.entry I g a)), .inr (some y),
    .inl (.published 1 (Round.entry I (Round.post I g a) b)), .inr (some z)]

variable (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (g d : Public.Group U P) {b : U}
    (xs : List U) (p : Nat) (watch : Watch) (ne : b ≠ a)

include ne

theorem following_round :
    let s := following a test turns guess
    let e := target p xs.length
    let tree := g.net.materialize g.seen
    let y := returned out t w 0 a e tree
    let ask := test b 1 y
    let z := if ask then returned out t w 1 b (e+1) tree else out ⟨b,e+1,tree⟩
    let pair := round I k out t w s.lock s.read a b xs p watch g
    (∃ qs, pair.1 = firstLog a b e ask ++ qs) ∧
      (∃ rs, pair.2 = firstReplies I a b g e y z ++ rs) := by
  intro s e tree y ask z pair
  have prior (y : Bits n) (hs : List (Response U P n)) (a b : Response U P n) :
      previous (hs ++ [a, .inr (some y)] ++ [b]) = some y := by
    simp [previous]
  unfold pair round
  simp only [window, counter, ite_eq_right ne, s, following, decide_true,
    Bool.true_or, ↓reduceIte, decide_eq_false ne, Bool.false_or, prior, Option.any_some,
    firstLog, second, firstReplies, List.cons_append, List.nil_append]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem following_report :
    let s := following a test turns guess
    let e := target p xs.length
    let tree := g.net.materialize g.seen
    let y := returned out t w 0 a e tree
    let ask := test b 1 y
    let z := if ask then returned out t w 1 b (e+1) tree else out ⟨b,e+1,tree⟩
    let tr := report I k out t w a b xs p watch s g d
    (∃ qs, tr.log = setupLog a b p watch xs ++ (firstLog a b e ask ++ qs)) ∧
      ∃ rs, tr.guess = guess (start I k out t w a b xs p watch ++
        (firstReplies I a b g e y z ++ rs)) := by
  intro s e tree y ask z tr
  obtain ⟨⟨qs, eq⟩, ⟨rs, same⟩⟩ := following_round a test turns guess I k out t w g xs p watch ne
  unfold tr report
  dsimp only
  rw [eq, same]
  simp only [List.append_assoc]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
