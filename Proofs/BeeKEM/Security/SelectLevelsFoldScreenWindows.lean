module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenCost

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq room ok pr

theorem flex_windows (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) (b : Nat) :
    ∃ (s : Schedule q) (X : FlexCase P bits m q) (D : Library m q) (j : Tokens m (expanded m q))
      (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexHard hh S s b X ∧ FlexMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ (Target.factor m q z : ℝ≥0∞) *
        (ε z + (charge D z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.C.player z 1 +
        magnitude (flexEvent hh S X (vote m)) z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,top⟩ := peak q (flexKI S hh T)
  obtain ⟨d,τ,B,fee,before,le⟩ := Target.flex_reduce S hh w.win ok.bits pm pq pr fast
  obtain ⟨X,D,j,c,ε,_,hard,mark,small,low⟩ := flex_cost (hh := hh) pm pq room ok w
    sec ⟨τ,d,B,fee,before⟩ b
  refine ⟨w,X,D,j,c,ε,hard,mark,small,fun z k hk ↦ ?_⟩
  have cap : flexKI S hh T z k = flexKI S hh T z (clipped q z k) := by
    rw [Phase.Private.flex_eq S hh T,magnitude,magnitude,Disclosure.flex_capped hh S T z k]
  rw [cap]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z) _))

theorem raw_windows (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) (b : Nat) :
    ∃ (s : Schedule q) (X : RawCase P bits m q) (D : Library m q) (j : Tokens m (expanded m q))
      (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawHard hh S s b X ∧ RawMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ (Target.factor m q z : ℝ≥0∞) *
        (ε z + (charge D z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.C.player (expanded m q) z 1 +
        magnitude (rawEvent hh S X (vote m)) z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,top⟩ := peak q (rawKI S hh A q)
  obtain ⟨d,τ,B,fee,before,le⟩ := Target.raw_reduce S hh w.win ok.bits pm pq pr fast
  obtain ⟨X,D,j,c,ε,_,hard,mark,small,low⟩ := raw_cost (hh := hh) pm pq room ok w
    sec out ⟨τ,d,B,fee,before⟩ b
  refine ⟨w,X,D,j,c,ε,hard,mark,small,fun z k hk ↦ ?_⟩
  have cap : rawKI S hh A q z k = rawKI S hh A q z (clipped q z k) := by
    rw [Phase.Private.raw_eq S hh A,magnitude,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  rw [cap]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z) _))

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
