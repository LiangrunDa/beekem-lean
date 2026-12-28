module

public import Proofs.BeeKEM.Security.LiveAdaptiveContinuation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Individual (Batch head)

variable {Ω : Type} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}

structure Trace (I : Public.Inputs U P) (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (g d z : Public.Group U P) (ys qs : List (Query U)) (tr : Transcript U) : Prop where
  timeline : Timeline I a b xs p g d
  batch : Batch a b xs p ys
  rest : Chain (Status.afterRound (a :: b :: xs) (head a b xs p watch ys)) d qs z
  dag : tr.dag = z.net.dag
  log : tr.log = head a b xs p watch ys ++ qs

def Outcome (I : Public.Inputs U P) (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (tr : Transcript U) : Prop :=
  ∃ g d z ys qs, Trace I a b xs p watch g d z ys qs tr

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (t : Nat → Bits n)
    (k : Nat) (w : Nat → Bool) (p : Nat) (watch : Watch) (s : Rules U P n)
    (good : (a :: b :: xs).Nodup) (ok : Observable a b xs p watch s)

include good ok

theorem derived : Outcome (D.publicInputs x) a b xs p watch
    ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) := by
  let I := D.publicInputs x
  let out := output D f x
  let us := a :: b :: xs
  let e := target p xs.length
  let used := spent (counter a e) us
  obtain ⟨g, d, time, pre, seen⟩ :=
    observed_initial p I k out t w (fun _ ↦ false) s.read watch good
  let pair := round I k out t w (fun _ ↦ false) s.read a b xs p watch g
  let hs := start I k out t w a b xs p watch ++ pair.2 ++ receipts us (us.zipIdx e)
  let front := head a b xs p watch pair.1
  have changes : Batch a b xs p pair.1 :=
    ⟨window_edits out t w I (fun _ ↦ false) s.read (counter a e) (g.net.materialize g.seen)
      g e 0 (start I k out t w a b xs p watch) us⟩
  have allowed : Follows (Status.afterRound us front) (s.tail hs) := by
    rw [show Status.afterRound us front = status a b xs p watch s hs from
      (status_eq a b xs p watch s I k out t w g).symm]
    exact ok hs
  obtain ⟨z, qs, guess, chain, final⟩ :=
    suffix I k out t w (prepend front) d used (challengeCount front) allowed
  have paired : Public.visible ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) =
      prepend front ⟨z.net.dag, qs, guess, false⟩ := by
    rw [D.derived_tree, Public.Inputs.tree, player, serial]
    erw [pre.state, pre.log, seen, Nat.zero_add]
    exact final
  have dag := congrArg Transcript.dag paired
  have logged := congrArg Transcript.log paired
  exact ⟨g, d, z, pair.1, qs, time, changes, chain, dag, logged⟩

theorem original : Outcome (D.publicInputs x) a b xs p watch
    (D.controller.source.game.run (player a b xs p watch s) k w (x,t)) := by
  rw [← D.original]
  exact derived D Data.unchanged x t k w p watch s good ok

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
