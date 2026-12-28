module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeWeight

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

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

variable {p : Test m q}

theorem Covers.sub (C : Covers D p) : RealSub q (excluded D) (someSlot p) :=
  fun _ _ _ cap _ run ↦ C.missed cap run.log.toActual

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

theorem flex_cost (C : Covers D p) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        Attention.mass q (flexWeights hh S T) (someSlot p) z k := by
  obtain ⟨j,c,ε,yes,small,low⟩ := flex_loss (hh := hh) pm pq room ok pr D sec fast
  exact ⟨j,c,ε,yes,small,fun z k pos ↦
    (low z k pos).trans (add_le_add le_rfl (flex_weight hh S T C.sub pos))⟩

theorem raw_cost (C : Covers D p) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        Attention.mass q (rawWeights hh S A q) (someSlot p) z k := by
  obtain ⟨j,c,ε,yes,small,low⟩ := raw_loss (hh := hh) pm pq room ok pr D sec out fast
  exact ⟨j,c,ε,yes,small,fun z k pos ↦
    (low z k pos).trans (add_le_add le_rfl (raw_weight hh S A q C.sub pos))⟩

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
