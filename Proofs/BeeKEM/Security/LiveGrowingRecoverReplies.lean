module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open IdealSecret Live.Wave

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U] (D : Data U Ω P n) (x : Ω)
    (a : U) (k : Nat)

def firstPairs :=
  ([(D.tape x a 1).key 0, D.initial x a].take k).map fun p ↦ (p, (D.keys x).sk p)

theorem first_archive :
    let I := D.publicInputs x
    let g := firstGroup I a
    g.net.archive (g.inbox a) a (.last k) =
      [(D.tape x a 1).key 0, D.initial x a].take k := by
  let I := D.publicInputs x
  let g := Public.Group.create a (I.initial a)
  change (Round.post I g a).net.archive ((Round.post I g a).inbox a) a (.last k) = _
  cases k with
  | zero => simp [Network.archive, Retention.keep]
  | succ k =>
    rw [rotate.prepend I g a k, List.take_succ_cons]
    congr 1
    · simp only [I, Data.publicInputs, Tree.plan_personal]
      rfl
    · cases k <;>
        simp [Network.archive, Retention.keep, Network.issued, Network.personal, Finset.filter_singleton, g,
          Public.Group.create, I, Data.publicInputs]

theorem first_held :
    let I := D.publicInputs x
    let s := I.snapshot (some (firstGroup I a)) k a
    s.seen = {1} ∧ s.held = firstPairs D x a k := by
  let I := D.publicInputs x
  have ne : (firstGroup I a).net.issued ((firstGroup I a).inbox a) a ≠ ∅ := by
    rw [firstGroup, rotate.newest]
    exact (Finset.insert_nonempty _ _).ne_empty
  refine ⟨firstBox I a, ?_⟩
  change (I.snapshot (some (firstGroup I a)) k a).held = _
  simp only [Public.Inputs.snapshot, Public.Inputs.retained, ite_eq_right ne]
  rw [first_archive D x a k]
  rfl

variable (I : Public.Inputs U P) (out : Public.Root U P → Bits n) (t : Nat → Bits n)
    (w : Nat → Bool) (b : U) (xs : List U) (r : Nat)

theorem responses_spliced :
    responses I k out t w (none, ∅) 0 (requests a b xs r) =
      insertAt (.inl (.snapshot (I.snapshot (some (firstGroup I a)) k a)))
        (responses I k out t w (none, ∅) 0 (Growing.requests a b xs r)) := by
  obtain ⟨rs, start⟩ := starts a b xs r
  let head : List (Request U) := [.create a [], .update a]
  have split : Growing.requests a b xs r = head ++ rs := start
  have extra : requests a b xs r = head ++ .compromise a :: rs := by
    rw [requests, split]
    rfl
  rw [split, extra, responses_split, responses_split I k out t w _ _ head rs,
    (firstRun I k a).state]
  rfl

def Collected (replies : List (Response U P n)) : Prop :=
  ∃ (s : Snapshot U P), ∃ rs, s.seen = {1} ∧ s.held = firstPairs D x a k ∧
    Received k out t w D x r a b xs (.inl (.ready (D.initial x)) :: rs) ∧
    replies = .inl (.ready (D.initial x)) :: insertAt (.inl (.snapshot s)) rs

variable {a b xs} (good : (a :: b :: xs).Nodup)
include good

theorem collected :
    Collected D x a k out t w b xs r (.inl (.ready (D.initial x)) ::
      responses (D.publicInputs x) k out t w (none, ∅) 0 (requests a b xs r)) := by
  let I := D.publicInputs x
  exact ⟨I.snapshot (some (firstGroup I a)) k a, _, (first_held D x a k).1,
    (first_held D x a k).2, received_responses k out t w D x r good,
    congrArg (List.cons _) (responses_spliced a k I out t w b xs r)⟩

theorem original_responses :
    ∃ rs, Collected D x a k (D.rootOutput x) t w b xs r rs ∧
      ∀ guess, (D.controller.source.game.run (player a b xs r guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, run⟩ := timeline D x k r good
  exact ⟨_, collected D x k (D.rootOutput x) t w r good,
    fun guess ↦ congrArg Transcript.guess (run.original t w D x guess)⟩

theorem derived_responses (f : Transform Ω n) :
    ∃ rs, Collected D x a k (output D f x) t w b xs r rs ∧
      ∀ guess, ((D.derived f).game.run (player a b xs r guess) k w (x,t)).guess =
        guess rs := by
  obtain ⟨_, _, _, run⟩ := timeline D x k r good
  exact ⟨_, collected D x k (output D f x) t w r good,
    fun guess ↦ congrArg Transcript.guess (run.derived t w D f x guess)⟩

end Proofs.BeeKEM.Security.Live.Growing.Recovery
