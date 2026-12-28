module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformSingleChallenge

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

example (src : Inputs S W m q r) (act : RawClient (channel S W m) q A) :
    RawControl (channel S W m) q (Single.raw q A) :=
  act.single src

example (src : Inputs S W m q r) (act : FlexClient (channel S W m) W T) :
    FlexControl (channel S W m) W (Single.flex T) :=
  act.single src

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se ph room err

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A) :
    UpTo (rawKI S hh A q) (amplify q (rawRisk S A q)) ∧ RawReliable S hh A q ∧
    UpTo (rawExcess S hh A q) (fun z k ↦ amplify q (rawRisk S A q) z k / 2) := by
  have result := act.bounds (hh := hh) box hk se out ph room err
  exact ⟨result.confidentiality,result.reliability,result.excess⟩

example (act : FlexClient (channel S W m) W T) :
    UpTo (flexKI S hh T) (amplify q (flexRisk S T)) ∧ FlexReliable S hh T ∧
    UpTo (flexExcess S hh T) (fun z k ↦ amplify q (flexRisk S T) z k / 2) := by
  have result := act.bounds (hh := hh) box hk se ph room err
  exact ⟨result.confidentiality,result.reliability,result.excess⟩

example (out : Frontier.Root S W) (act : RawClient (channel S W m) q A)
    (size : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    UniformSmall (rawKI S hh A q) ∧ RawReliable S hh A q ∧ UniformSmall (rawExcess S hh A q) :=
  act.secure_of_size box hk se out ph room err size

example (act : FlexClient (channel S W m) W T)
    (size : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) :
    UniformSmall (flexKI S hh T) ∧ FlexReliable S hh T ∧ UniformSmall (flexExcess S hh T) :=
  act.secure_of_size box hk se ph room err size

end BeeKEMUniformSingleChallenge
