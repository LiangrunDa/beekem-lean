module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderClose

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

def FlexRefusal (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ a : TaggedRun P bits m q,
    Negligible (fun z ↦ magnitude (flexEvent hh S a.C (overdue a.C.d)) z 1)

def FlexAtOne (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type}
    (T : Tagged P bits m q σ r), FlexFast T → ∀ p : Flags m, Flex p T →
      Negligible (fun z ↦ flexKI S hh T z 1)

def RawRefusal (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ a : PlainRun P bits m q,
    Negligible (fun z ↦ magnitude (rawEvent hh S a.C (overdue a.C.d)) z 1)

def RawAtOne (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type}
    (A : Phase.Private.Original P bits m σ r), RawFast q A → ∀ p : Flags m, Raw p q A →
      Negligible (fun z ↦ rawKI S hh A q z 1)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))

include room ok sec in
theorem flex_ordered_iff :
    FlexAtOne hh S m q ↔ FlexRefusal hh S m q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro one a
    exact (flex_iff pm pq room ok sec a).mp
      (one (PolyBound.const 0) a.C.player a.C.fast a.flags a.ordered)
  intro pass r pr σ T fee p ord
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  let a : TaggedRun P bits m q := ⟨p,B,rule⟩
  have tiny := (flex_iff pm pq room ok sec a).mpr (pass a)
  exact (tiny.mul_poly (Target.factor_poly pm pq)).mono le

include room ok sec in
theorem flex_necessary (pass : Target.FlexTest hh S m q) : FlexRefusal hh S m q := by
  intro a
  apply (flex_iff pm pq room ok sec a).mp
  exact (pass a.C.d a.C.player a.C.fast a.C.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

include ok sec in
theorem flex_check (pass : FlexRefusal (Varying.positive q) S m q) :
    Immediate.FlexCheck S m q := by
  intro σ T fee fixed
  obtain ⟨p,ord⟩ := flex_of_fixed fixed
  exact (flex_ordered_iff pm pq (Family.enough q) ok sec).mpr pass
    (PolyBound.const 0) T fee p ord

end

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))

include room ok sec out in
theorem raw_ordered_iff :
    RawAtOne hh S m q ↔ RawRefusal hh S m q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro one a
    exact (raw_iff pm pq room ok sec out a).mp
      (one (PolyBound.const 0) a.C.player a.C.fast a.flags a.ordered)
  intro pass r pr σ A fee p ord
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  let a : PlainRun P bits m q := ⟨p,B,rule⟩
  have tiny := (raw_iff pm pq room ok sec out a).mpr (pass a)
  exact (tiny.mul_poly (Target.factor_poly pm pq)).mono le

include room ok sec out in
theorem raw_necessary (pass : Target.RawTest hh S m q) : RawRefusal hh S m q := by
  intro a
  apply (raw_iff pm pq room ok sec out a).mp
  exact (pass a.C.d a.C.player a.C.fast a.C.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

include ok sec out in
theorem raw_check (pass : RawRefusal (Varying.positive q) S m q) :
    Immediate.RawCheck S m q := by
  intro σ A fee fixed
  obtain ⟨p,ord⟩ := raw_of_fixed fixed
  exact (raw_ordered_iff pm pq (Family.enough q) ok sec out).mpr pass
    (PolyBound.const 0) A fee p ord

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
