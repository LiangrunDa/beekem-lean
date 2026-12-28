module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Rules U P n h)

def wave (g : Public.Group U P) :=
  round I k out t w (fun _ ↦ false) s.read a b xs p watch g

def gathered (g : Public.Group U P) :=
  let us := a :: b :: xs
  start I k out t w a b xs p watch ++ (wave I k out t w a b xs p watch s g).2 ++
    receipts us (us.zipIdx (target p xs.length))

def replies (g d : Public.Group U P) :=
  let us := a :: b :: xs
  let e := target p xs.length
  let ys := (wave I k out t w a b xs p watch s g).1
  let before := gathered I k out t w a b xs p watch s g
  let plan := s.late before
  let z := rolled I plan.times d us
  let used := spent (counter a e) us
  let prefixLog := head a b xs p watch ys
  let later := responses I k out t w (some d, used) (challengeCount prefixLog) (moves plan.times us)
  before ++ (later ++ snapshots I k (us.filter plan.expose) z)

def Outcome (tr : Transcript U) : Prop :=
  ∃ g d,
    let plan := s.late (gathered I k out t w a b xs p watch s g)
    let ys := (wave I k out t w a b xs p watch s g).1
    Completed I a b xs p watch g d ys plan.times plan.expose tr ∧
      tr.guess = s.guess (replies I k out t w a b xs p watch s g d)

variable {a b xs} {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (good : (a :: b :: xs).Nodup)
include good

theorem derived :
    Outcome (D.publicInputs x) k (output D f x) t w a b xs p watch s
      ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) := by
  let I := D.publicInputs x
  let val := output D f x
  let us := a :: b :: xs
  let e := target p xs.length
  let c := counter a e
  let used := spent c us
  let z := online I k val t w (fun _ ↦ false) s.read (none, ∅) 0 [.inl (.ready I.initial)]
    (initial a b xs p watch)
  obtain ⟨g, d, ok, trace, seen⟩ :=
    observed_initial p I k val t w (fun _ ↦ false) s.read watch good
  let hs := gathered I k val t w a b xs p watch s g
  let plan := s.late hs
  let members := us.filter plan.expose
  let last := rolled I plan.times d us
  let ys := (wave I k val t w a b xs p watch s g).1
  let qs := head a b xs p watch ys
  have turns := rolled.run I k used plan.times ok.joined.active (List.Subset.refl us)
  rw [ok.joined.rank] at turns
  have all := trace.append (turns.append (expose_run I k used last members))
  have earlier : Sum.inl (.ready I.initial) :: responses I k val t w (none, ∅) 0 z.1 = hs :=
    (replay I k val t w (fun _ ↦ false) s.read (none, ∅) 0 [.inl (.ready I.initial)]
      (initial a b xs p watch)).2.symm.trans seen
  have late :
      responses I k val t w (some d, used) (challengeCount qs) (moves plan.times us ++ expose members) =
      responses I k val t w (some d, used) (challengeCount qs) (moves plan.times us) ++
        snapshots I k members last := by
    rw [responses_split, turns.state, expose_responses]
    rfl
  have eq := online_log a b xs p watch s D f x k t w
  dsimp only at eq
  erw [seen, finish, all.state, all.log, responses_split, trace.state, trace.log,
    Nat.zero_add, late, ← List.cons_append, earlier] at eq
  have change : Batch a b xs p ys :=
    ⟨window_edits val t w I (fun _ ↦ false) s.read c (g.net.materialize g.seen) g e 0
      (start I k val t w a b xs p watch) us⟩
  have graph := congrArg Transcript.dag eq
  have logged := congrArg Transcript.log eq
  have judged := congrArg Transcript.guess eq
  exact ⟨g, d, ⟨ok, change, graph, logged⟩, judged⟩

theorem original :
    Outcome (D.publicInputs x) k (D.rootOutput x) t w a b xs p watch s
      (D.controller.source.game.run (player a b xs p watch s) k w (x,t)) := by
  rw [← D.original]
  exact derived k t w p watch s D Data.unchanged x good

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
