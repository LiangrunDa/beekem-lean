module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideWindows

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

theorem flex_loss (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        magnitude (flexGap hh S T (excluded D)) z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨j,c,ε,yes,small,low⟩ := flex_windows (hh := hh) pm pq room ok pr D sec fast
  refine ⟨j,c,ε,yes,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.flex_eq]
  exact Cutoff.plus (low z k hk)

theorem flex_close (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T)
    (pass : Cutoff.FlexReports (Varying.positive (expanded m q)) S m (expanded m q) (fun _ ↦ True)) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ flexGap hh S T (excluded D) z (clipped q z k)) := by
  obtain ⟨j,c,ε,yes,small,low⟩ := flex_windows (hh := hh) pm pq room ok pr D sec fast
  exact ⟨_,small.add ((pass c j trivial yes).mul_poly (multiplier_poly pm pq D)),low⟩

theorem flex_iff (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T)
    (pass : Cutoff.FlexReports (Varying.positive (expanded m q)) S m (expanded m q) (fun _ ↦ True)) :
    UniformSmall (flexKI S hh T) ↔ WindowSmall q (flexGap hh S T (excluded D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_close pm pq room ok pr D sec fast pass).iff_small,window_iff]

theorem raw_loss (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        magnitude (rawGap hh S A q (excluded D)) z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨j,c,ε,yes,small,low⟩ := raw_windows (hh := hh) pm pq room ok pr D sec out fast
  refine ⟨j,c,ε,yes,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.raw_eq]
  exact Cutoff.plus (low z k hk)

theorem raw_close (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A)
    (pass : Cutoff.RawReports (Varying.positive (expanded m q)) S m (expanded m q) (fun _ ↦ True)) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ rawGap hh S A q (excluded D) z (clipped q z k)) := by
  obtain ⟨j,c,ε,yes,small,low⟩ := raw_windows (hh := hh) pm pq room ok pr D sec out fast
  exact ⟨_,small.add ((pass c j trivial yes).mul_poly (multiplier_poly pm pq D)),low⟩

theorem raw_iff (D : Library m q) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A)
    (pass : Cutoff.RawReports (Varying.positive (expanded m q)) S m (expanded m q) (fun _ ↦ True)) :
    UniformSmall (rawKI S hh A q) ↔ WindowSmall q (rawGap hh S A q (excluded D)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_close pm pq room ok pr D sec out fast pass).iff_small,window_iff]

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
