module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderMenu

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))
    (a : TaggedRun P bits m q)
include sec

theorem flex_close :
    Residual.Close (fun z _ ↦ totalFlex hh S a.C.player z 1)
      (fun z _ ↦ flexEvent hh S a.C (overdue a.C.d) z 1) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  exact at_one (g := flexEvent hh S a.C (overdue a.C.d))
    (u := flexEvent hh S a.C ((Reads.book pm pq a.flags).gap a.C.d (Slice.clear a.C.d)))
    ((Reads.book pm pq a.flags).flex_gap pm pq room ok sparse a.C (tests a))
    (flex_zero pm pq a.ordered)

theorem flex_iff :
    Negligible (fun z ↦ flexKI S hh a.C.player z 1) ↔
      Negligible (fun z ↦ magnitude (flexEvent hh S a.C (overdue a.C.d)) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  simp only [Phase.Private.flex_eq]
  exact one_iff (flex_close pm pq room ok sec a)

end

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
    (a : PlainRun P bits m q)
include sec out

theorem raw_close :
    Residual.Close (fun z _ ↦ totalRaw m q h hh S a.C.player z 1)
      (fun z _ ↦ rawEvent hh S a.C (overdue a.C.d) z 1) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  exact at_one (g := rawEvent hh S a.C (overdue a.C.d))
    (u := rawEvent hh S a.C ((Reads.book pm pq a.flags).gap a.C.d (Slice.clear a.C.d)))
    ((Reads.book pm pq a.flags).raw_gap pm pq room ok sparse a.C (tests a) (out a))
    (raw_zero pm pq a.ordered)

theorem raw_iff :
    Negligible (fun z ↦ rawKI S hh a.C.player q z 1) ↔
      Negligible (fun z ↦ magnitude (rawEvent hh S a.C (overdue a.C.d)) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  simp only [Phase.Private.raw_eq]
  exact one_iff (raw_close pm pq room ok sec out a)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
