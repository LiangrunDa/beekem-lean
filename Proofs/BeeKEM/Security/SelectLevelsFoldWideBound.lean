module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideEmpty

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Cutoff (FlexSays RawSays vote)

def multiplier (D : Library m q) (z : Nat) := Target.factor m q z * Cutoff.charge D z

theorem multiplier_poly (pm : PolyBound m) (pq : PolyBound q) (D : Library m q) :
    PolyBound (multiplier D) :=
  (Target.factor_poly pm pq).mul (Cutoff.charge_poly pm pq D)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include pm pq room ok pr

theorem flex_bound (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) (good : FlexSafe D s T) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, flexKI S hh T z (s.win z) ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨Y,valid,le⟩ := flex_target S hh ok.bits pm pq pr fast good
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := D.flex_loss (hh := hh) pm pq room ok Y sec
  obtain ⟨X,_,_,yes,rate⟩ := Cutoff.flex_report pm (Forecast.poly pm pq) mark
  refine ⟨j,X,_,yes,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  specialize low z _ (s.pos z)
  rw [cap,flex_empty Y valid,sub_zero,rate] at low
  rw [multiplier,Nat.cast_mul,mul_assoc,← mul_add]
  refine (le z).trans (mul_le_mul_right ?_ _)
  rw [Phase.Private.flex_eq]
  exact low

theorem raw_bound (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) (good : RawSafe D s A) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, rawKI S hh A q z (s.win z) ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨Y,valid,le⟩ := raw_target S hh ok.bits pm pq pr fast good
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := D.raw_loss (hh := hh) pm pq room ok Y sec out
  obtain ⟨X,_,_,yes,rate⟩ := Cutoff.raw_report pm (Forecast.poly pm pq) mark
  refine ⟨j,X,_,yes,small.mul_poly (Target.factor_poly pm pq),fun z ↦ ?_⟩
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  specialize low z _ (s.pos z)
  rw [cap,raw_empty Y valid,sub_zero,rate] at low
  rw [multiplier,Nat.cast_mul,mul_assoc,← mul_add]
  refine (le z).trans (mul_le_mul_right ?_ _)
  rw [Phase.Private.raw_eq]
  exact low

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
