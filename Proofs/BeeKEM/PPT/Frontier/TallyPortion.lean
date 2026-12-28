module

public import Proofs.BeeKEM.PPT.Frontier.TallyBase
public import Proofs.BeeKEM.PPT.Frontier.TallyPublic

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

noncomputable def portion (S : Setup P bits) (m q : Nat → Nat) (z k : Nat) (b : Bool)
    (A : Draw (P z) (m z) (q z) (Varying.height q z) → Player (P z) (bits z) (m z)) : ℝ :=
  (law (draws (S.S z) (m z) (q z) (Varying.height q z)) (uniform (bits z))).real
    ((generate (m z) (q z) _ (Varying.positive q z) (S.K z) (S.e z)).derivedEvent
      (Derived.transform (S.enc z) (S.decode z)) A k b)

noncomputable def rate (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (b : Bool) (z k d : Nat) : ℝ :=
  mean fun t : Fin (count r z) ↦ mean fun l : Draws S m q z ↦
    portion S m q z k b fun x ↦
      hidden (mix d (bank (Varying.positive q z) x)
        (bank (Varying.positive q z) (side S m q z l).1.1.1))
        ((T z t).value (Derived.tags x)).value (S.fill z) k

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
