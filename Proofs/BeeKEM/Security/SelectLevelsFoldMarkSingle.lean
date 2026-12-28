module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkReduction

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexSingle (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ (a : TaggedRun P bits m q) (j : Tokens m q), FlexMarked hh S a j →
    Negligible (fun z ↦ flexKI S hh a.C.player z 1)

def RawSingle (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) : Prop :=
  ∀ (a : PlainRun P bits m q) (j : Tokens m q), RawMarked hh S a j →
    Negligible (fun z ↦ rawKI S hh a.C.player q z 1)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_single :
    FlexAtOne hh S m q ↔ FlexSingle hh S m q := by
  constructor
  · exact fun pass c _ _ ↦ pass (PolyBound.const 0) c.C.player c.C.fast c.flags c.ordered
  intro pass r pr σ T fee p ord
  obtain ⟨j,c,ε,_,mark,small,le⟩ := flex_reduction pm pq room ok sec pr ord fee
  exact (small.add ((pass c j mark).mul_poly (loss_poly pm pq))).mono le

theorem flex_refusal :
    FlexRefusal hh S m q ↔ FlexSingle hh S m q :=
  (flex_ordered_iff pm pq room ok sec).symm.trans (flex_single pm pq room ok sec)

end

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_single :
    RawAtOne hh S m q ↔ RawSingle hh S m q := by
  constructor
  · exact fun pass c _ _ ↦ pass (PolyBound.const 0) c.C.player c.C.fast c.flags c.ordered
  intro pass r pr σ A fee p ord
  obtain ⟨j,c,ε,_,mark,small,le⟩ := raw_reduction pm pq room ok sec out pr ord fee
  exact (small.add ((pass c j mark).mul_poly (loss_poly pm pq))).mono le

theorem raw_refusal :
    RawRefusal hh S m q ↔ RawSingle hh S m q :=
  (raw_ordered_iff pm pq room ok sec out).symm.trans (raw_single pm pq room ok sec out)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
