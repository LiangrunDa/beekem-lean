module

public import Scratch.BeeKEMPPT.LendScreen
public import Scratch.BeeKEMPPT.LendMeanBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count flexPlayer)
open Select.Meter (Actor)
open Training (Draws side)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

def trace (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (F : Mask (m z) (q z)) : Transcript (User (m z)) :=
  (Census.scene S m q z k i j).play b (Copies.adapt
    (funds F (Varying.positive q z) (S.fill z) (Census.sample S m q z j))
    (Census.starts S T z j a))

private theorem trace_eq (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (F : Mask (m z) (q z)) :
    trace S T z k a i b j F =
      Training.observed (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z) k
        (fun ids ↦ Copies.player
          (funds F (Varying.positive q z) (S.fill z) (Census.sample S m q z j))
          (flexPlayer T a.val z ids))
        (S.pad z) i b (side S m q z j) := by
  unfold Training.observed Screen.view Data.derivedView Public.Inputs.tree
  rw [Before.eval]
  rfl

private theorem independent (T : Phase.Private.Tagged P bits m q σ r) (z : Nat)
    (a : Fin (count r z)) (u : Copies.Bank (P z) (m z) (q z))
    (ids : Wide.Slot (q z) → (P z).PK) :
    Redact.Independent (Copies.player u (flexPlayer T a.val z ids)) := by
  simp only [flexPlayer, Actor.tagged, Phase.Private.fix_eq, Actor.select]
  rw [← Copies.realize]
  exact (Copies.only u _ _).independent

theorem visible (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (F : Mask (m z) (q z)) :
    Polar.Aligns (Polar.mask (User (m z)) k ∅) k
      (observation S m q z k F (guard S T z k a) i b j) (trace S T z k a i b j F) := by
  let D := generate (m z) (q z) _ (Varying.positive q z) (S.K z) (S.e z)
  let x := Census.sample S m q z j
  let u := funds F (Varying.positive q z) (S.fill z) x
  let ids := Derived.tags x
  let v := Position.extend (side S m q z j).1.1.2 (S.pad z)
  have eq := Polar.align D (Notice.transform S m q z) k
    (Copies.player u (flexPlayer T a.val z ids)) (S.fill z) (Polar.mask (User (m z)) k ∅)
    x (FlexEnd.At.cut i b) v
  rw [independent T z a u ids] at eq
  rw [trace_eq]
  unfold observation Training.observed Lend.guard
  rw [ScreenLog.current lo hi]
  exact eq

theorem real (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (F : Mask (m z) (q z)) :
    Levels.Replay.RealLog (q z) (Varying.positive q z) k (trace S T z k a i b j F) := by
  rw [trace_eq]
  exact Training.observed_real
    (fun ids ↦ Copies.player_lim _ (Training.flex_bounded (fun _ ↦ T) z k a ids))
    (Levels.Family.space q z)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
