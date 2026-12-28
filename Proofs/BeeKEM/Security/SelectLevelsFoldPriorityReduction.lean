module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityBound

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

namespace Primary

open Instant.Priority (Key First slots inspect)
open Pinned.Ancestry (audit)
open Cutoff (vote)
variable {z : Nat} {d : Target.Selectors m q} {p : Flags m}

def loss (d : Target.Selectors m q) (z : Nat) := Target.factor m q z * width d z

theorem loss_poly (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    PolyBound (loss d) :=
  (Target.factor_poly pm pq).mul (width_poly pm pq d)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}

include room ok

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_reduction (pr : PolyBound r) (ord : Flex p T) (fee : FlexFast T) :
    ∃ (j : Addresses m q) (c : TaggedRun P bits m q) (ε : Nat → ℝ≥0∞),
      c.flags = p ∧ FlexSays hh S c j ∧ Negligible ε ∧
      ∀ z, flexKI S hh T z 1 ≤
        ε z + (loss c.C.d z : ℝ≥0∞) * magnitude (flexEvent hh S c.C (vote m)) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  obtain ⟨j,c,ε,flags,target,mark,small,low⟩ :=
    flex_bound (hh := hh) pm pq room ok sec ⟨p,B,rule⟩
  obtain ⟨X,same,dst,yes,rate⟩ := flex_report pm pq mark
  refine ⟨j,X,_,same.trans flags,yes,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  rw [loss,dst,target,← rate,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

end

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_reduction (pr : PolyBound r) (ord : Raw p q A) (fee : RawFast q A) :
    ∃ (j : Addresses m q) (c : PlainRun P bits m q) (ε : Nat → ℝ≥0∞),
      c.flags = p ∧ RawSays hh S c j ∧ Negligible ε ∧
      ∀ z, rawKI S hh A q z 1 ≤
        ε z + (loss c.C.d z : ℝ≥0∞) * magnitude (rawEvent hh S c.C (vote m)) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,rule,le⟩ := ord.target (S := S) (hh := hh) ok.bits pm pq pr 1 fee
  obtain ⟨j,c,ε,flags,target,mark,small,low⟩ :=
    raw_bound (hh := hh) pm pq room ok sec out ⟨p,B,rule⟩
  obtain ⟨X,same,dst,yes,rate⟩ := raw_report pm pq mark
  refine ⟨j,X,_,same.trans flags,yes,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  rw [loss,dst,target,← rate,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

end

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
