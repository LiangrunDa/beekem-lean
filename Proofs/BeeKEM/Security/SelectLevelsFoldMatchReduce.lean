module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchMenu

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

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {p : Flags m} {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}

include room ok

theorem flex_reduce (sec : WithRegistration S q reveal (tagged pm pq S G))
    (pr : PolyBound r) (good : G p) (ord : Flex p T) (fee : FlexFast T) :
    ∃ (j : Tokens m q) (c : TaggedSet P bits m q G) (ε : Nat → ℝ≥0∞),
      c.val.flags = p ∧ FlexMarked hh S c.val j ∧ Negligible ε ∧
      ∀ z, flexKI S hh T z 1 ≤
        ε z + (loss m q z : ℝ≥0∞) * flexKI S hh c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  obtain ⟨j,c,ε,flags,_,mark,small,low⟩ :=
    flex_bound (hh := hh) pm pq room ok sec ⟨⟨p,B,rule⟩,good⟩
  refine ⟨j,c,_,flags,mark,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  rw [loss,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

theorem raw_reduce (sec : WithRegistration S q reveal (plain pm pq S G))
    (out : ∀ a : PlainSet P bits m q G, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq S G a))
    (pr : PolyBound r) (good : G p) (ord : Raw p q A) (fee : RawFast q A) :
    ∃ (j : Tokens m q) (c : PlainSet P bits m q G) (ε : Nat → ℝ≥0∞),
      c.val.flags = p ∧ RawMarked hh S c.val j ∧ Negligible ε ∧
      ∀ z, rawKI S hh A q z 1 ≤
        ε z + (loss m q z : ℝ≥0∞) * rawKI S hh c.val.C.player q z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  obtain ⟨j,c,ε,flags,_,mark,small,low⟩ :=
    raw_bound (hh := hh) pm pq room ok sec out ⟨⟨p,B,rule⟩,good⟩
  refine ⟨j,c,_,flags,mark,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  rw [loss,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

end Restricted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
