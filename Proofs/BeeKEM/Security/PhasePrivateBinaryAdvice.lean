module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryUniversal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Universal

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

def advice (q t : Nat → Nat) (z : Nat) : Fin (q z+3) :=
  ⟨clipped q z (t z), Nat.lt_succ_of_le (Oracle.RandomBits.clipped_le q z (t z))⟩

def freeze {X : Nat → Type} (q t : Nat → Nat) (A : Nat → DrawCode r X) : DrawCode r X :=
  fun z i ↦ let c := A (advice q t z).val z i
            ⟨c.value,c.steps+q z+4⟩

variable (t : Nat → Nat)

theorem freeze_raw (A : Nat → Original P bits m σ r) (pq : PolyBound q) (ready : RawReady q A) :
    RawFast q (freeze q t A) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := ready
  refine ⟨⟨_,(pp.add pq).add (PolyBound.const 4),?_⟩,u,pu,fun z i ↦ fee _ z i⟩
  intro z i
  exact Nat.add_le_add_right (Nat.add_le_add_right (setup _ z i) (q z)) 4

theorem rawActor_eq (A : Nat → Original P bits m σ r) (z : Nat) :
    rawActor (freeze q t A) q z = rawActor (A (clipped q z (t z))) q z := rfl

theorem freeze_flex (A : Nat → Tagged P bits m q σ r) (pq : PolyBound q) (ready : FlexReady A) :
    FlexFast (freeze q t A) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := ready
  refine ⟨⟨_,(pp.add pq).add (PolyBound.const 4),?_⟩,u,pu,fun z i ↦ fee _ z i⟩
  intro z i
  exact Nat.add_le_add_right (Nat.add_le_add_right (setup _ z i) (q z)) 4

theorem flexActor_eq (A : Nat → Tagged P bits m q σ r) (z : Nat) :
    flexActor (freeze q t A) z = flexActor (A (clipped q z (t z))) z := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem PlainWin.window (pq : PolyBound q) (ok : PlainWin hh S m q r) : RawWin hh S m q r := by
  intro σ A ready
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact UniformSmall.iff_schedules.mp (ok _ (freeze_raw t A pq ready)) t ht

theorem plain_win (pq : PolyBound q) : PlainWin hh S m q r ↔ RawWin hh S m q r :=
  ⟨PlainWin.window pq,RawWin.constant⟩

theorem PlainKI.window (pq : PolyBound q) (ok : PlainKI hh S m q r) : RawKI hh S m q r := by
  intro σ A ready
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact UniformSmall.iff_schedules.mp (ok _ (freeze_raw t A pq ready)) t ht

theorem plain_ki (pq : PolyBound q) : PlainKI hh S m q r ↔ RawKI hh S m q r :=
  ⟨PlainKI.window pq,RawKI.constant⟩

theorem TaggedWin.window (pq : PolyBound q) (ok : TaggedWin hh S m q r) : FlexWin hh S m q r := by
  intro σ A ready
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact UniformSmall.iff_schedules.mp (ok _ (freeze_flex t A pq ready)) t ht

theorem tagged_win (pq : PolyBound q) : TaggedWin hh S m q r ↔ FlexWin hh S m q r :=
  ⟨TaggedWin.window pq,FlexWin.constant⟩

theorem TaggedKI.window (pq : PolyBound q) (ok : TaggedKI hh S m q r) : FlexKI hh S m q r := by
  intro σ A ready
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact UniformSmall.iff_schedules.mp (ok _ (freeze_flex t A pq ready)) t ht

theorem tagged_ki (pq : PolyBound q) : TaggedKI hh S m q r ↔ FlexKI hh S m q r :=
  ⟨TaggedKI.window pq,FlexKI.constant⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem PlainWin.ki (pq : PolyBound q) (ok : PlainWin hh S m q r) : PlainKI hh S m q r :=
  RawKI.constant (RawWin.ki pq (PlainWin.window pq ok))

theorem TaggedWin.ki (pq : PolyBound q) (ok : TaggedWin hh S m q r) : TaggedKI hh S m q r :=
  FlexKI.constant (FlexWin.ki pq (TaggedWin.window pq ok))

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm pq ph room small

theorem plain_iff : PlainKI hh S m q r ↔ PlainWin hh S m q r :=
  (plain_ki pq).trans ((raw_iff pm pq ph room small).trans (plain_win pq).symm)

theorem tagged_iff : TaggedKI hh S m q r ↔ TaggedWin hh S m q r :=
  (tagged_ki pq).trans ((flex_iff pm pq ph room small).trans (tagged_win pq).symm)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Universal
