module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchPlans

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Restricted

open Pinned.Ancestry (groups audit)

variable {G : Flags m → Prop}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev TaggedSet (P : Nat → Suite) (bits m q : Nat → Nat) (G : Flags m → Prop) :=
  {a : TaggedRun P bits m q // G a.flags}

def tagged (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (G : Flags m → Prop)
    (a : TaggedSet P bits m q G) :=
  taggedMenu pm pq S a.val

def FlexSingle (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) (G : Flags m → Prop) :=
  ∀ (a : TaggedSet P bits m q G) (j : Tokens m q), FlexMarked hh S a.val j →
    Negligible (fun z ↦ flexKI S hh a.val.C.player z 1)

abbrev PlainSet (P : Nat → Suite) (bits m q : Nat → Nat) (G : Flags m → Prop) :=
  {a : PlainRun P bits m q // G a.flags}

def plain (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (G : Flags m → Prop)
    (a : PlainSet P bits m q G) :=
  plainMenu pm pq S a.val

def RawSingle (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) (G : Flags m → Prop) :=
  ∀ (a : PlainSet P bits m q G) (j : Tokens m q), RawMarked hh S a.val j →
    Negligible (fun z ↦ rawKI S hh a.val.C.player q z 1)

def root (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (G : Flags m → Prop)
    (a : PlainSet P bits m q G) :=
  plainRoot pm pq S a.val

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_bound (sec : WithRegistration S q reveal (tagged pm pq S G))
    (a : TaggedSet P bits m q G) :
    ∃ (j : Tokens m q) (c : TaggedSet P bits m q G) (ε : Nat → ℝ≥0∞),
      c.val.flags = a.val.flags ∧ c.val.C.d = a.val.C.d ∧
      FlexMarked hh S c.val j ∧ Negligible ε ∧
      ∀ z, flexKI S hh a.val.C.player z 1 ≤
        ε z + ((groups pm pq).size z : ℝ≥0∞) * flexKI S hh c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  let c := a.val
  have near := (Pinned.Ancestry.real pm pq c.C.d).flex_active (hh := hh) pm pq room sparse c.C
  have close := at_one (g := flexEvent hh S c.C (overdue c.C.d))
    (u := flexEvent hh S c.C ((Reads.book pm pq c.flags).gap c.C.d (Slice.clear c.C.d)))
    ((Reads.book pm pq c.flags).flex_gap pm pq room ok sparse c.C (tests a))
    (flex_zero pm pq c.ordered)
  obtain ⟨ε,small,low⟩ := one_bound (close_trans close (one_close near).symm)
  obtain ⟨j,B,flags,target,report,le⟩ := flex_extract (hh := hh) (S := S) pm pq c
  refine ⟨j,⟨B,flags.symm ▸ a.property⟩,ε,flags,target,report,small,fun z ↦ ?_⟩
  rw [Phase.Private.flex_eq S hh a.val.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

theorem raw_bound (sec : WithRegistration S q reveal (plain pm pq S G))
    (out : ∀ a : PlainSet P bits m q G, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq S G a))
    (a : PlainSet P bits m q G) :
    ∃ (j : Tokens m q) (c : PlainSet P bits m q G) (ε : Nat → ℝ≥0∞),
      c.val.flags = a.val.flags ∧ c.val.C.d = a.val.C.d ∧
      RawMarked hh S c.val j ∧ Negligible ε ∧
      ∀ z, rawKI S hh a.val.C.player q z 1 ≤
        ε z + ((groups pm pq).size z : ℝ≥0∞) * rawKI S hh c.val.C.player q z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  let c := a.val
  have near := (Pinned.Ancestry.real pm pq c.C.d).raw_active (hh := hh) pm pq room sparse c.C
  have close := at_one (g := rawEvent hh S c.C (overdue c.C.d))
    (u := rawEvent hh S c.C ((Reads.book pm pq c.flags).gap c.C.d (Slice.clear c.C.d)))
    ((Reads.book pm pq c.flags).raw_gap pm pq room ok sparse c.C (tests a) (out a))
    (raw_zero pm pq c.ordered)
  obtain ⟨ε,small,low⟩ := one_bound (close_trans close (one_close near).symm)
  obtain ⟨j,B,flags,target,report,le⟩ := raw_extract (hh := hh) (S := S) pm pq c
  refine ⟨j,⟨B,flags.symm ▸ a.property⟩,ε,flags,target,report,small,fun z ↦ ?_⟩
  rw [Phase.Private.raw_eq S hh a.val.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

end Restricted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
