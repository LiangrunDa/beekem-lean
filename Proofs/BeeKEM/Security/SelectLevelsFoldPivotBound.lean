module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotMass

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (C : ByTables p)

include pm pq room ok C

theorem flex_bound (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (T : FlexCase P bits m q) (b : Nat) :
    ∃ (B : Library m q) (j : Tokens m (expanded m q))
      (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T.player z k ≤
        ε z + (Cutoff.charge B z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
          Attention.mass q (flexLaw hh S T) (outside p T.d b) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,same⟩ := implemented C (flexLaw hh S T) T.d pm pq b
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := B.flex_loss (hh := hh) pm pq room ok T sec
  obtain ⟨X,_,_,yes,rate⟩ := flex_report pm (Forecast.poly pm pq) mark
  refine ⟨B,j,X,ε,yes,small,fun z k pos ↦ ?_⟩
  specialize low z k pos
  rw [same.flex T,rate] at low
  rw [Phase.Private.flex_eq]
  exact (plus low).trans (add_le_add_right
    (flex_weight T (sub C (flexLaw hh S T) T.d pq b) pos) _)

theorem raw_bound (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (A : RawCase P bits m q) (b : Nat) :
    ∃ (B : Library m q) (j : Tokens m (expanded m q))
      (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A.player q z k ≤
        ε z + (Cutoff.charge B z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
          Attention.mass q (rawLaw hh S A) (outside p A.d b) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,same⟩ := implemented C (rawLaw hh S A) A.d pm pq b
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := B.raw_loss (hh := hh) pm pq room ok A sec out
  obtain ⟨X,_,_,yes,rate⟩ := raw_report pm (Forecast.poly pm pq) mark
  refine ⟨B,j,X,ε,yes,small,fun z k pos ↦ ?_⟩
  specialize low z k pos
  rw [same.raw A,rate] at low
  rw [Phase.Private.raw_eq]
  exact (plus low).trans (add_le_add_right
    (raw_weight A (sub C (rawLaw hh S A) A.d pq b) pos) _)

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
