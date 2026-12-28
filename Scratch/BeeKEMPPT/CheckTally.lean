module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformPair

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)

include box in
example (a : FlexClient (channel S W m) W T) :
    ∃ f : Tally.Reader, Tally.Efficient f ∧
    ∀ z k, 1 ≤ k → k ≤ q z + 2 →
      (Tally.factor m q z : ℝ) * Tally.gap S W (Tally.coins S m q r) f z k =
        totalFlex (Varying.positive q) S T z k -
          totalFlex (Varying.positive q) S (Tally.independent S q T) z k :=
  a.pair_reader box

include box hk se ph room err

example (a : FlexClient (channel S W m) W T) (f : Tally.Reader)
    (rep : Tally.Represents S W T f) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude
      (Levels.Family.cut q (Tally.gap S W (Tally.coins S m q r) f))) :=
  a.pair_iff box hk se ph room err rep

example (out : Root S W) (a : FlexClient (channel S W m) W T) : FlexSecure hh S T :=
  a.secure_of_root box hk se out ph room err

end BeeKEMUniformPair
