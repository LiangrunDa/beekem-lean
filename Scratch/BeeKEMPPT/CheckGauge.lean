module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformGauge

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
include box

example (client : FlexClient (channel S W m) W T) :
    ∃ t : Proofs.BeeKEM.Security.PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      ∀ z, (Tally.factor m q z : ℝ)^2 * (Gauge.score p t z : ℝ) =
        Gauge.energy q (fun z k ↦ totalFlex (Varying.positive q) S T z k -
          totalFlex (Varying.positive q) S (Tally.independent S q T) z k) z :=
  Gauge.build box client

include hk se room

example (out : Root S W) (client : RawClient (channel S W m) q A) :
    UniformSmall (rawKI S hh A q) :=
  RawClient.ki box hk se out room client

example (out : Root S W) (a : Machine.Program) :
    UniformSmall (rawKI S hh (Machine.raw a (channel S W m) r) q) :=
  Machine.raw_ki box hk se out room a

example (client : FlexClient (channel S W m) W T)
    {t : Proofs.BeeKEM.Security.PPT.Test} (eq : Gauge.Exact p T t) :
    UniformSmall (flexKI S hh T) ↔ Cslib.Crypto.Negligible (Gauge.score p t) :=
  FlexClient.ki_iff_score box hk se room client eq

include ph err in
example (a : Machine.Program) :
    ∃ t : Proofs.BeeKEM.Security.PPT.Test, Cslib.Crypto.IsPPTTest t ∧
      Gauge.Exact p (Machine.tagged a (channel S W m) W q r) t ∧
      (FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
        Cslib.Crypto.Negligible (Gauge.score p t)) :=
  Machine.flex_score box hk se ph room err a

end BeeKEMUniformGauge
