module

public import Proofs.BeeKEM.PPT.Frontier.TallyPortion
public import Proofs.BeeKEM.PPT.Frontier.TallyAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {p : Inputs S W m q r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem replay_mean (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (b : Bool) (z k : Nat) (c : Coord (m z) (q z)) (d : Nat) :
    rate S T b z k d = runMean S T b z k c d := by
  classical
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold rate runMean
  refine congrArg mean (funext fun t ↦ ?_)
  refine Eq.trans ?_ (Phase.Learning.mean_switch (fun j l ↦ runBit S T b z k c d t
    (side S m q z j) (side S m q z l))).symm
  refine congrArg mean (funext fun l ↦ ?_)
  let transform : Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z) :=
    Derived.transform (S.enc z) (S.decode z)
  let F := fun x : Draw (P z) (m z) (q z) (Varying.height q z) ↦
    hidden (mix d (bank (Varying.positive q z) x)
      (bank (Varying.positive q z) (side S m q z l).1.1.1))
      ((T z t).value (Derived.tags x)).value (S.fill z) k
  have law := mapped_law (Varying.positive q z) (S.K z) (S.e z) transform k F (S.pad z) b (Copies.pick c)
    (S.S z) (fun _ ↦ Copies.bound _ _ _ _)
  refine law.trans ?_
  refine (Training.side_mean S m q z (fun s ↦ Game.Accept k true
    (mapped_output (Varying.positive q z) (S.K z) (S.e z) transform k F (S.pad z) b (Copies.pick c) s))).trans ?_
  refine congrArg mean (funext fun j ↦ ?_)
  have v := Training.side_valid S m q z j
  have self : Apart (Varying.positive q z) c (side S m q z j).1.1.1 (side S m q z j).1.1.1 :=
    ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  let s := side S m q z j
  let u := tableFor (Varying.positive q z) d s (side S m q z l)
  have h := test_iff (fun ids ↦ ((T z t).value ids).value) (Varying.positive q z) c
    (S.enc z) (S.parse z) (S.fill z) k
    (S.pad z) b u s s (Nat.lt_succ_self _) v self rfl
  have same : mapped_output (Varying.positive q z) (S.K z) (S.e z) transform k F
      (S.pad z) b (Copies.pick c) s =
      mapped_output (Varying.positive q z) (S.K z) (S.e z) transform k
        (fun x ↦ hidden u ((T z t).value (Derived.tags x)).value (S.fill z) k) (S.pad z) b (Copies.pick c) s := by
    unfold mapped_output
    dsimp only
    congr 1
  rw [← same] at h
  unfold runBit replay
  exact if_congr h.symm rfl rfl

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
