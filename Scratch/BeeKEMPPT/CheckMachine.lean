module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformMachines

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

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
example (hm : Turing.MultiTapeTM.ComputableInPolyTime m Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encUnary) : (∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r)) ↔
    (∀ {τ : Nat → Type} (U : Phase.Private.Tagged P bits m q τ r),
      FlexClient (channel S W m) W U → FlexSecure hh S U) :=
  Machine.all_flex_iff S W q r hh hm

include box hk se ph room

example (out : Root S W) (correct : Negligible S.error)
    {check : RoundCheck} (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check)
    (a : Machine.Program) : RawSecure hh S (Machine.raw a (channel S W m) r) q :=
  Machine.raw_checked box hk se out ph room correct time ok a

include err

example (out : Root S W) (a : Machine.Program) :
    RawSecure hh S (Machine.raw a (channel S W m) r) q :=
  Machine.raw_secure box hk se out ph room err a

example (a : Machine.Program) : ∃ f : Tally.Reader, Tally.Efficient f ∧
    Tally.Represents S W (Machine.tagged a (channel S W m) W q r) f ∧
    (FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (Residual.magnitude
        (Levels.Family.cut q (Tally.gap S W (Tally.coins S m q r) f)))) :=
  Machine.flex_test box hk se ph room err a

end BeeKEMUniformMachines
