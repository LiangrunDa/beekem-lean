module

public import Proofs.BeeKEM.Security.OraclePaperBook
public import Proofs.BeeKEM.Security.PhasePrivateBinaryMain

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

abbrev Choice := Bool → Nat → Nat

variable (unit : Nat → Nat) (pick : Choice)

def rawEntry (j : Bool × Nat) :=
  let i := pick j.1 j.2
  let R := raw j.1 q A
  rawClass (rawBook hh S room R i j.2) hh S (fun a ↦ expand (coins m q h S i j.2) (R a)) unit

def rawMenu (j : Bool × Nat) := Menu.original S (rawEntry hh S room A unit pick j)

def flexMenu (j : Bool × Nat) :=
  let i := pick j.1 j.2
  let R := flex j.1 T
  Menu.tagged S (flexClass (flexBook hh S room R i j.2) hh S
    (fun a ↦ expand (coins m q h S i j.2) (R a)) unit)

def Root : Prop :=
  ∀ j, RandomBits.Unary.Root S.S S.T q S.e
    (RandomBits.Original.publicClass S.T (rawEntry hh S room A unit pick j))

def RawRisk : Prop :=
  ∀ b d, Accuracy (d+2) (magnitude (tailRisk (q := q) hh S (fun _ ↦ Data.unchanged) r
    (fun j z _ ↦ rawPlayer q A j z) b (pick b d) d))

def FlexRisk : Prop :=
  ∀ b d, Accuracy (d+2) (magnitude (tailRisk hh S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T) b (pick b d) d))

def RawCriterion (reveal : Bool) : Prop :=
  ∃ pick, Menu.Public S q reveal (rawMenu hh S room A unit pick) ∧
    Root hh S room A unit pick ∧ RawRisk (q := q) hh S A pick

def FlexCriterion (reveal : Bool) : Prop :=
  ∃ pick, Menu.Public S q reveal (flexMenu hh S room T unit pick) ∧ FlexRisk hh S T pick

variable (ok : S.Fast) (pq : PolyBound q) (reveal : Bool)

include ok pq

theorem raw_iff : RawCriterion hh S room A unit reveal ↔ RawTest hh S room A unit := by
  constructor
  · rintro ⟨f,pub,root,risk⟩ b d
    have sec := pub.item (b,d)
    exact ⟨f b d,⟨sec.hk,sec.se,root (b,d)⟩,risk b d⟩
  · intro tests
    choose f valid risk using tests
    refine ⟨f,(Menu.public_iff pq ok).mpr ?_,fun j ↦ (valid j.1 j.2).out,risk⟩
    exact fun j ↦ ⟨(valid j.1 j.2).hk,(valid j.1 j.2).se⟩

theorem flex_iff : FlexCriterion hh S room T unit reveal ↔ FlexTest hh S room T unit := by
  constructor
  · rintro ⟨f,pub,risk⟩ b d
    have sec := pub.item (b,d)
    exact ⟨f b d,⟨sec.hk,sec.se⟩,risk b d⟩
  · intro tests
    choose f valid risk using tests
    refine ⟨f,(Menu.public_iff pq ok).mpr ?_,risk⟩
    exact fun j ↦ ⟨(valid j.1 j.2).hk,(valid j.1 j.2).se⟩

variable {unit reveal}
    (pm : PolyBound m) (ph : PolyBound h) (pr : PolyBound r)
    (pu : PolyBound unit) (correct : Negligible S.error)

include pm ph pr pu correct

theorem raw_main (active : RawFast q A) (test : RawCriterion hh S room A unit reveal) :
    RawSecure hh S A q :=
  Binary.raw_checked hh S room A ok pm pq ph pr pu correct active
    ((raw_iff hh S room A unit ok pq reveal).mp test)

theorem flex_main (active : FlexFast T) (test : FlexCriterion hh S room T unit reveal) :
    FlexSecure hh S T :=
  Binary.flex_checked hh S room T ok pm pq ph pr pu correct active
    ((flex_iff hh S room T unit ok pq reveal).mp test)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Registry
