module

public import Proofs.BeeKEM.PPT.Frontier.LearnFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits}

def accept (m q : Nat → Nat) (y : Layers.Card × Word) : Bool :=
  let log := left (right y.2)
  let guess := readBit (right (right y.2)) 0
  let ok := Inspect.predicate (left y.2) log y.1.1.1.2 && guess
  (ok && Inspect.targeted log y.1.2) && Training.gate m q y

theorem accept_time (sz : Sizes S m q r) : Moving.Gate.Fast (accept m q) := by
  have card := ComputableInPolyTime.fst Layers.cardEncoding encBits
  have tr := ComputableInPolyTime.snd Layers.cardEncoding encBits
  have log := left_time (right_time tr)
  have guess := readBit_time.comp ((right_time (right_time tr)).prod (.const 0))
  have ok := Inspect.predicate_time (left_time tr) log card.fst'.fst'.snd'
  have mark := Inspect.targeted_time log card.snd'
  exact bool_and' (bool_and' (bool_and' ok guess) mark) (Training.gate_fast sz)

theorem accept_iff (m q : Nat → Nat) (z k : Nat) (t : Word) (i : Wide.Slot (q z))
    (x : Transcript (User (m z))) (run : Replay.RealLog (q z) (Varying.positive q z) k x) :
    accept m q ((((z,k),t),i.val),reportCode (q z) x) = true ↔
      Screen.Accept k i.val x ∧ Every (Q := q z) (Varying.positive q z) k x := by
  rw [accept,Bool.and_eq_true]
  refine (and_congr ?_ Iff.rfl).trans (and_congr_right fun hit ↦ Training.gate_iff m q z k t i x run hit)
  simp only [reportCode,left_pair,right_pair,Bool.and_eq_true,
    Inspect.predicate_iff (Ranking.dag_bound run),Inspect.targeted_iff,
    Screen.Accept,Game.Accept,Screen.Marked,Common.Targets,Common.all,true_and]
  rfl

private theorem accept_guess (m q : Nat → Nat) (z k : Nat) (t : Word) (i : Wide.Slot (q z))
    (x : Transcript (User (m z)))
    (hit : accept m q ((((z,k),t),i.val),reportCode (q z) x) = true) : x.guess = true := by
  simp only [accept,reportCode,right_pair,Bool.and_eq_true] at hit
  exact hit.1.1.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

private theorem shadow_of_guess {flex : Bool} {X : Players P bits m q r} (lim : Bounded X)
    {z k : Nat} {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)}
    {bit : Bool} {j : Draws S m q z} (yes : (shadow S flex X z k a i bit j).guess = true) :
    shadow S flex X z k a i bit j = actual S flex X z k a i bit j := by
  let s := side S m q z j
  let x := s.1.1.1
  let M := blank (m z) (q z)
  let y := Levels.adjust M x
  let hh := Varying.positive q z
  let A := X z k a
  let D := generate (m z) (q z) (Varying.height q z) hh (S.K z) (S.e z)
  let f := mode S flex m q z
  let u := ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend s.1.1.2 (S.pad z))
  have tree : D.derivedView f (Levels.watched M A) k y =
      Levels.firstTree M hh (flavor S flex z) (S.fill z) k A (S.pad z) x :=
    Levels.firstTree_eq M hh (flavor S flex z) (S.fill z) k A (S.pad z)
      (matches_mode S flex m q z) (lim z k a) (Family.space q z) (side_valid S m q z j)
  have same : Screen.view D f k (Levels.watched M A y) y u = shadow S flex X z k a i bit j :=
    congrArg (ReadTree.eval u) tree
  exact same.symm.trans (Levels.watched_positive M hh (S.K z) (S.e z) f k A y u
    ((congrArg Transcript.guess same).trans yes))

theorem accept_shadow {flex : Bool} {X : Training.Players P bits m q r} (lim : Training.Bounded X)
    (z k : Nat) (t : Word) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (bit : Bool) (j : Training.Draws S m q z) :
    accept m q ((((z,k),t),i.val),reportCode (q z) (Training.shadow S flex X z k a i bit j)) = true ↔
      Training.Good S flex X z k a i bit j := by
  have eq := accept_iff m q z k t i (actual S flex X z k a i bit j) (real_log lim)
  constructor
  · intro yes
    have guess := accept_guess m q z k t i _ yes
    rw [shadow_of_guess lim guess] at yes
    exact eq.mp yes
  intro good
  rw [Training.shadow_eq lim good.1]
  exact eq.mpr good

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool
