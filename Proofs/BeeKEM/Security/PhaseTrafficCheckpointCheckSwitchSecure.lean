module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchCode
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

open MeasureTheory Oracle Private.Window
open Private (RawSecure FlexSecure)
open Sampling (Setup)

variable {P : Nat → Suite} {h n unit : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P (widths n)) (vote : Bool → Ballot)
    (room : ∀ z, Nat.clog 2 32 < h z) (ok : S.Fast)
    (ph : PolyBound h) (pu : PolyBound unit) (correct : Negligible S.error)
include room ok ph pu correct

local notation "R" => Book.raw ledger hh S (Last.plainOnly queries (plain P n vote)) unit
local notation "T" => Book.flex ledger hh S (Last.tagOnly (derived P n vote)) unit

theorem raw_secure
    (hk : RandomBits.Unary.HKR S.S S.T queries (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T R)))
    (se : RandomBits.Unary.CPA S.S S.T queries (Atomic.length P (widths n))
      (RandomBits.Original.encryptionClass S.T R))
    (out : RandomBits.Unary.Root S.S S.T queries S.e (RandomBits.Original.publicClass S.T R)) :
    RawSecure hh S (plain P n vote) queries :=
  ledger.raw_all hh S (plain P n vote) room ok (PolyBound.const 2) (PolyBound.const 30)
    ph (PolyBound.const 1) pu (PolyBound.const 32) fast correct hk se out
    (plain_fast P n vote) (raw P n vote).all

theorem flex_secure
    (hk : RandomBits.Unary.HKR S.S S.T queries (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T T)))
    (se : RandomBits.Unary.CPA S.S S.T queries (Atomic.length P (widths n))
      (RandomBits.Tagged.encryptionClass S.T T)) :
    FlexSecure hh S (derived P n vote) :=
  ledger.flex_all hh S (derived P n vote) room ok (PolyBound.const 2) (PolyBound.const 30)
    ph (PolyBound.const 1) pu (PolyBound.const 32) fast correct hk se
    (derived_fast P n vote) (flex P n vote).all

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
