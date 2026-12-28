module

public import Proofs.BeeKEM.Security.OraclePaperWireBook
public import Proofs.BeeKEM.Security.PhasePrivateBinaryCore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Registry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Window.Extra (expand)
open Oracle.Paper (Menu)

open Oracle.Paper (Wire)

variable (B : Wire S) (ok : S.Fast) (cheap : B.Fast) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r) {unit : Nat → Nat}
    (pu : PolyBound unit) {reveal : Bool}

include ok cheap pm pq ph pr pu

theorem raw_wire (correct : Negligible S.error) (active : RawFast q A) (pick : Choice)
    (sec : B.Secure q reveal (Wire.audited S (rawMenu hh S room A unit pick)))
    (out : Root hh S room A unit pick) (risk : RawRisk (q := q) hh S A pick) :
    RawSecure hh S A q :=
  raw_main hh S room A ok pq pm ph pr pu correct (reveal := reveal) active
    ⟨pick,(Wire.audited_iff ok pq cheap).mp sec,out,risk⟩

theorem flex_wire (correct : Negligible S.error) (active : FlexFast T) (pick : Choice)
    (sec : B.Secure q reveal (Wire.audited S (flexMenu hh S room T unit pick)))
    (risk : FlexRisk hh S T pick) : FlexSecure hh S T :=
  flex_main hh S room T ok pq pm ph pr pu correct (reveal := reveal) active
    ⟨pick,(Wire.audited_iff ok pq cheap).mp sec,risk⟩

theorem raw_wire_perfect (perfect : ∀ z x, S.failure z x = false)
    (active : RawFast q A) (pick : Choice)
    (sec : B.Secure q reveal (rawMenu hh S room A unit pick))
    (out : Root hh S room A unit pick) (risk : RawRisk (q := q) hh S A pick) :
    RawSecure hh S A q :=
  raw_main hh S room A ok pq pm ph pr pu (S.perfect perfect) (reveal := reveal) active
    ⟨pick,(Wire.perfect_iff ok pq cheap perfect).mp sec,out,risk⟩

theorem flex_wire_perfect (perfect : ∀ z x, S.failure z x = false)
    (active : FlexFast T) (pick : Choice)
    (sec : B.Secure q reveal (flexMenu hh S room T unit pick))
    (risk : FlexRisk hh S T pick) : FlexSecure hh S T :=
  flex_main hh S room T ok pq pm ph pr pu (S.perfect perfect) (reveal := reveal) active
    ⟨pick,(Wire.perfect_iff ok pq cheap perfect).mp sec,risk⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Registry
