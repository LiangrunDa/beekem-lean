module

public import Proofs.BeeKEM.Security.OraclePaperCore
public import Proofs.BeeKEM.Security.PhasePrivateBinaryOracle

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

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) {unit : Nat → Nat} (pu : PolyBound unit)
    (perfect : ∀ z x, S.failure z x = false) {reveal : Bool}

include ok pm pq ph pr pu perfect

theorem raw_perfect (active : RawFast q A) (pick : Choice)
    (hk : Paper.HKR S.S reveal (Menu.primary S q (rawMenu hh S room A unit pick)))
    (se : Paper.CPA S.S (Atomic.length P bits) (Menu.encryptions S q (rawMenu hh S room A unit pick)))
    (out : Root hh S room A unit pick) (risk : RawRisk (q := q) hh S A pick) :
    RawSecure hh S A q :=
  raw_main hh S room A ok pq pm ph pr pu (S.perfect perfect) (reveal := reveal) active
    ⟨pick,(Menu.perfect_iff pq ok perfect).mpr ⟨hk,se⟩,out,risk⟩

theorem flex_perfect (active : FlexFast T) (pick : Choice)
    (hk : Paper.HKR S.S reveal (Menu.primary S q (flexMenu hh S room T unit pick)))
    (se : Paper.CPA S.S (Atomic.length P bits) (Menu.encryptions S q (flexMenu hh S room T unit pick)))
    (risk : FlexRisk hh S T pick) :
    FlexSecure hh S T :=
  flex_main hh S room T ok pq pm ph pr pu (S.perfect perfect) (reveal := reveal) active
    ⟨pick,(Menu.perfect_iff pq ok perfect).mpr ⟨hk,se⟩,risk⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Registry
