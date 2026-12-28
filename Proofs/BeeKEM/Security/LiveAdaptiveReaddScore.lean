module

public import Proofs.BeeKEM.Security.LiveAdaptiveReaddSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wave.Return (back)

variable {Ω : Type} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (k p r : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (t : Nat → Bits n) (w : Nat → Bool)

def player (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (judge : Round.Judge U P n) :=
  Continuation.player a b xs p watch (rules a b r judge)

include good

theorem derived (judge : Round.Judge U P n) :
    let I := D.publicInputs x
    let tr := (D.derived f).game.run (player a b xs p r watch judge) k w (x,t)
    ∃ g d, Reached I a b xs p r watch g d tr ∧
      tr.guess = judge (history I k r (output D f x) t w a b xs p watch g d) := by
  intro I tr
  obtain ⟨g, d, h, eq⟩ := observed I k r (output D f x) t w judge p watch good
  have actual := (D.derived_tree f k (player a b xs p r watch judge) x t w).trans eq
  have dag := congrArg Transcript.dag actual
  have log := congrArg Transcript.log actual
  have guessed := congrArg Transcript.guess actual
  exact ⟨g,d,⟨h,dag,log⟩,guessed⟩

theorem original (judge : Round.Judge U P n) :
    let I := D.publicInputs x
    let tr := D.controller.source.game.run (player a b xs p r watch judge) k w (x,t)
    ∃ g d, Reached I a b xs p r watch g d tr ∧
      tr.guess = judge (history I k r (D.rootOutput x) t w a b xs p watch g d) := by
  rw [← D.original]
  exact derived D Data.unchanged x k p r watch good t w judge

theorem held (judge : Round.Judge U P n) (pos : 0 < k) (le : k ≤ r) :
    let tr := (D.derived f).game.run (player a b xs p r watch judge) k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    ∃ hs : List (Response U P n), tr.guess = judge hs ∧
      ∃ snap, Sum.inl (.snapshot snap) ∈ hs ∧ Query.compromise a snap.seen ∈ tr.log ∧
        Individual.Seen us e snap.seen ∧
        snap.held = latestPairs D x a (e + us.length + 2 + r) k := by
  intro tr us e
  let I := D.publicInputs x
  obtain ⟨g, d, ok, eq⟩ := derived D f x k p r watch good t w judge
  let z := final I r a b d
  let s := I.snapshot (some z) k a
  let used := spent (counter a e) us
  have pair := pair_of_timeline I ok.timeline
  have phase := Rejoin.Active.rotations I k used (active I pair) List.mem_cons_self r
  have ready : Rotated I (back I b a d).seen a (back I b a d).rank r z :=
    ⟨_, pair.merged I, rfl, Recovery.Trail.refl _, rfl⟩
  refine ⟨_, eq, s, ?_, ok.late.1, ok.late.2, ?_⟩
  · unfold history requests
    dsimp only
    rw [responses_split, phase.state]
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  · have count : (back I b a d).rank = e + us.length + 2 :=
      (Rejoin.next I _ _ _).trans (congrArg (· + 2) ok.timeline.joined.rank)
    rw [← count]
    exact ready.held D x rfl pos le

theorem scored (pos : 0 < k) (le : k ≤ r) :
    let I := D.publicInputs x
    let tr := (D.derived f).game.run (player a b xs p r watch (fun _ ↦ true)) k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    ∃ g d, Reached I a b xs p r watch g d tr ∧
      Rejoin.Change a (I.initial a) (e+us.length) (final I r a b d) ∧
      Query.compromise a (earlyView (p+1)) ∈ tr.log ∧
      Query.compromise a ((final I r a b d).inbox a) ∈ tr.log ∧
      ∀ y i, (y,i) ∈ us.zipIdx e → Screen.Accept k (i-1) tr := by
  intro I tr us e
  obtain ⟨g, d, ok, yes⟩ := derived D f x k p r watch good t w (fun _ ↦ true)
  have batch : Individual.Batch a b xs p (records (counter a e) e us) :=
    ⟨List.forall₂_same.mpr (fun _ _ ↦ .same _)⟩
  have prior : Query.compromise a (earlyView (p+1)) ∈ tr.log := by
    rw [show tr.log = _ from ok.logged]
    exact List.mem_append_left _ (batch.initial watch)
  exact ⟨g, d, ok, ok.cycle_change, prior, ok.late.1, fun _ _ hit ↦ ok.scored hit pos le yes⟩

theorem scored_original (pos : 0 < k) (le : k ≤ r) :
    let I := D.publicInputs x
    let tr := D.controller.source.game.run (player a b xs p r watch (fun _ ↦ true)) k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    ∃ g d, Reached I a b xs p r watch g d tr ∧
      Rejoin.Change a (I.initial a) (e+us.length) (final I r a b d) ∧
      Query.compromise a (earlyView (p+1)) ∈ tr.log ∧
      Query.compromise a ((final I r a b d).inbox a) ∈ tr.log ∧
      ∀ y i, (y,i) ∈ us.zipIdx e → Screen.Accept k (i-1) tr := by
  rw [← D.original]
  exact scored D Data.unchanged x k p r watch good t w pos le

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd
