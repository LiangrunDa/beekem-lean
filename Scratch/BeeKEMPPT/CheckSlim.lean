module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformSlim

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
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se room err

open Levels Levels.Online Classical Batch.Path

example (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3) :
    ∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_four box hk se room err few

example (single : ∀ᶠ z in Filter.atTop, m z = 0) (a : Machine.Program) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.solo box hk se room err single a

example (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3)
    (client : FlexClient (channel S W m) W T) :
    UniformSmall (flexKI S hh T) ∧ FlexReliable S hh T ∧ UniformSmall (flexExcess S hh T) :=
  client.secure_of_four box hk se room err few

example (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 6)
    (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (After.missed S T
      (fun z _ _ i t ↦ ¬ (1 ≤ m z ∧ 4 ≤ q z ∧ ∃ x, Accounting.blind x i t)))) :=
  client.seven_iff box hk se room err few

omit err in
example (few : ∀ᶠ z in Filter.atTop, m z = 0 ∨ q z ≤ 3)
    (correct : Negligible S.error)
    {check : RoundCheck} (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check) :
    ∀ a : Machine.Program, FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.checked_four box hk se room few correct time ok

end BeeKEMUniformSlim
