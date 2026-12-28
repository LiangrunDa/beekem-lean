module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetUniform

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

noncomputable def totalCharge (m q : Nat → Nat) (z : Nat) :=
  Target.factor m q z * charge m q (ceiling m q) z

theorem totalCharge_poly (pm : PolyBound m) (pq : PolyBound q) (size : PolyBound (ceiling m q)) :
    PolyBound (totalCharge m q) :=
  (Target.factor_poly pm pq).mul (charge_poly pm pq size)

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

variable (size : PolyBound (ceiling m q)) (pr : PolyBound r)

include pm pq room ok size pr

theorem flex_all_windows (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S (ceiling m q)))
    (fast : FlexFast T) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedSheet P bits m q (ceiling m q)) (ε : Nat → ℝ≥0∞),
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤
        ε z + (totalCharge m q z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,top⟩ := peak q (flexKI S hh T)
  obtain ⟨a,τ,B,fee,before,le⟩ := Target.flex_reduce S hh w.win ok.bits pm pq pr fast
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := flex_uniform (hh := hh) pm pq room ok size
    sec ⟨τ,a,B,fee,before⟩
  refine ⟨j,c,_,mark,small.mul_poly (Target.factor_poly pm pq),fun z k hk ↦ ?_⟩
  have cap : flexKI S hh T z k = flexKI S hh T z (clipped q z k) := by
    rw [Phase.Private.flex_eq S hh T,magnitude,magnitude,Disclosure.flex_capped hh S T z k]
  rw [cap,totalCharge,Nat.cast_mul,mul_assoc,← mul_add]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z _ (w.pos z)) _))

theorem raw_all_windows (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S (ceiling m q)))
    (out : ∀ c : PlainSheet P bits m q (ceiling m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S (ceiling m q) c))
    (fast : RawFast q A) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainSheet P bits m q (ceiling m q)) (ε : Nat → ℝ≥0∞),
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤
        ε z + (totalCharge m q z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,top⟩ := peak q (rawKI S hh A q)
  obtain ⟨a,τ,B,fee,before,le⟩ := Target.raw_reduce S hh w.win ok.bits pm pq pr fast
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := raw_uniform (hh := hh) pm pq room ok size
    sec out ⟨τ,a,B,fee,before⟩
  refine ⟨j,c,_,mark,small.mul_poly (Target.factor_poly pm pq),fun z k hk ↦ ?_⟩
  have cap : rawKI S hh A q z k = rawKI S hh A q z (clipped q z k) := by
    rw [Phase.Private.raw_eq S hh A,magnitude,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  rw [cap,totalCharge,Nat.cast_mul,mul_assoc,← mul_add]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z _ (w.pos z)) _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
