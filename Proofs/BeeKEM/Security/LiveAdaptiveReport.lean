module

public import Proofs.BeeKEM.Security.LiveAdaptiveObserved

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}

def report (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (s : Decisions U P n h) (g d : Public.Group U P) : Transcript U :=
  let us := a :: b :: xs
  let e := target p xs.length
  let c := counter a e
  let pair := round I k out t w s.lock s.read a b xs p watch g
  let qs := setupLog a b p watch xs ++ (pair.1 ++ relayLog us c (us.zipIdx e))
  let hs := start I k out t w a b xs p watch ++ pair.2 ++ receipts us (us.zipIdx e)
  let r := (s.rotations hs).val
  let z := rolled I r d us
  let replies := responses I k out t w (some d, spent c us) (challengeCount qs) (moves r us)
  ⟨z.net.dag, qs ++ (moveLog r (e+us.length) us ++ exposeLog z us),
    s.guess (hs ++ (replies ++ snapshots I k us z)), false⟩

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (x : Ω) (t : Nat → Bits n) (p : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (s : Decisions U P n h)

include good

theorem derived_report :
    let I := D.publicInputs x
    ∃ g d, Timeline I a b xs p g d ∧
      Public.visible ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) =
        report I k (output D f x) t w a b xs p watch s g d := by
  intro I
  let out := output D f x
  let us := a :: b :: xs
  let e := target p xs.length
  let c := counter a e
  let used := spent c us
  let z := online I k out t w s.lock s.read (none, ∅) 0 [.inl (.ready I.initial)]
    (initial a b xs p watch)
  obtain ⟨g, d, ok, trace, seen⟩ := observed_initial p I k out t w s.lock s.read watch good
  let pair := round I k out t w s.lock s.read a b xs p watch g
  let qs := setupLog a b p watch xs ++ (pair.1 ++ relayLog us c (us.zipIdx e))
  let hs := start I k out t w a b xs p watch ++ pair.2 ++ receipts us (us.zipIdx e)
  let r := (s.rotations hs).val
  let last := rolled I r d us
  have turns := rolled.run I k used r ok.joined.active (List.Subset.refl us)
  rw [ok.joined.rank] at turns
  have all := trace.append (turns.append (expose_run I k used last us))
  have earlier : Sum.inl (.ready I.initial) :: responses I k out t w (none, ∅) 0 z.1 = hs :=
    (replay I k out t w s.lock s.read (none, ∅) 0 [.inl (.ready I.initial)]
      (initial a b xs p watch)).2.symm.trans seen
  have late : responses I k out t w (some d, used) (challengeCount qs) (moves r us ++ expose us) =
      responses I k out t w (some d, used) (challengeCount qs) (moves r us) ++
        snapshots I k us last := by
    rw [responses_split, turns.state, expose_responses]
    rfl
  refine ⟨g, d, ok, ?_⟩
  rw [derived_log, seen, remaining, all.state, all.log, responses_split, trace.state, trace.log,
    Nat.zero_add, late, ← List.cons_append, earlier]
  rfl

theorem original_report :
    let I := D.publicInputs x
    ∃ g d, Timeline I a b xs p g d ∧
      Public.visible (D.controller.source.game.run (player a b xs p watch s) k w (x,t)) =
        report I k (D.rootOutput x) t w a b xs p watch s g d := by
  rw [← D.original]
  exact derived_report D Data.unchanged k w x t p watch good s

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
