module

public import Proofs.BeeKEM.PPT.Frontier.LearnPlayers
public import Proofs.BeeKEM.PPT.Frontier.LearnLaw
public import Proofs.BeeKEM.PPT.Frontier.LearnFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

def mode (S : Setup P bits) (flex : Bool) (m q : Nat → Nat) (z : Nat) :
    Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z) :=
  if flex then Derived.transform (S.enc z) (S.decode z) else Data.unchanged

theorem matches_mode (S : Setup P bits) (flex : Bool) (m q : Nat → Nat) (z : Nat) :
    Select.Matches (flavor S flex z) (S.e z) (mode S flex m q z) := by
  cases flex
  · exact Select.plain_matches (S.e z)
  · exact Select.derived_matches (S.enc z) (S.parse z)

def actual (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (j : Draws S m q z) : Transcript (User (m z)) :=
  observed (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a) (S.pad z)
    i bit (side S m q z j)

def Bounded (X : Players P bits m q r) : Prop :=
  ∀ z k a tags, Game.QueryBound (X z k a tags) (q z+1)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

theorem real_log (lim : Bounded X) :
    Replay.RealLog (q z) (pos z) k (actual S flex X z k a i bit j) :=
  observed_real (lim z k a) (Family.space q z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem shadow_eq (lim : Bounded X)
    (hit : Screen.Accept k i.val (actual S flex X z k a i bit j)) :
    shadow S flex X z k a i bit j = actual S flex X z k a i bit j :=
  align (pos z) (S.K z) (S.e z) (mode S flex m q z) (flavor S flex z) (S.fill z) k
    (X z k a) (S.pad z) _ _ (matches_mode S flex m q z) (lim z k a) (Family.space q z)
    (side_valid S m q z j) hit.1.2

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Classical in
theorem miss_mean (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (E : Transcript (User (m z)) → Prop) (bit : Bool) :
    Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a) i
      (S.S z) E bit =
    mean fun j ↦ let t := actual S flex X z k a i bit j
      if Screen.Accept k i.val t ∧ ¬ E t then (1 : ℝ) else 0 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let V := fun t : Transcript (User (m z)) ↦ Screen.Accept k i.val t ∧ ¬ E t
  refine ((event_law (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a)
    (S.pad z) i (S.S z) bit V).trans (side_mean S m q z
      (fun s ↦ V (observed (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a)
        (S.pad z) i bit s)))).trans ?_
  refine congrArg mean (funext fun j ↦ ?_)
  dsimp only [actual,V]
  split <;> rfl

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
