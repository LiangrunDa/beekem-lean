module

public import Proofs.BeeKEM.PPT.Frontier.RankTape
public import Proofs.BeeKEM.PPT.Frontier.RankPass
public import Proofs.BeeKEM.PPT.Frontier.RankSum

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Levels.Family (PublicEvent)

def allTargets (m q d : Nat → Nat) : Rule m q :=
  fun z k _ x ↦ Each (Q := q z) (Varying.positive q z) k (d z) x

def leftOut (m q d : Nat → Nat) : PublicEvent m :=
  fun z k x ↦ Game.Accept k true x ∧ ¬ Each (Q := q z) (Varying.positive q z) k (d z) x

def allRule (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Selects d (allTargets m q d) where
  code x := every m q d (x.1.1.1,x.2)
  fast := by
    have ok := every_fast sz time
    unfold EndClient.Fast at ok
    have c := ComputableInPolyTime.fst Layers.cardEncoding encBits
    exact ok.comp (c.fst'.fst'.prod (ComputableInPolyTime.snd _ _))
  apt _ _ i _ hit good := good i hit
  correct z k _ i x run hit := by
    have eq := every_iff d z k x run hit.1
    exact ⟨fun good ↦ ⟨eq.mpr good,(good i hit).1⟩,fun yes ↦ eq.mp yes.1⟩

open Batch.Path (diff)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem collect (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (d : Nat → Nat) (lim : ∀ z a tags, Game.QueryBound (X z a tags) (q z+1)) :
    Records.loss S f X (repeatRule r (allTargets m q d)) =
    fun z k ↦ mean fun j ↦ diff (Groups.originalRate (Varying.positive q z) (S.K z)
      (S.e z) (f z) k (X z j) (S.S z) (fun _ ↦ leftOut m q d z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  refine congrArg mean (funext fun a ↦ ?_)
  exact Groups.sum_miss (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a)
    (S.S z) (Each (Q := q z) (Varying.positive q z) k (d z)) (lim z a)

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
