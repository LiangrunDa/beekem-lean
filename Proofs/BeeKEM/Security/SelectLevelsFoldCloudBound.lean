module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudHard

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

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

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

theorem flex_votes (b : Nat) (C : ∃ D : Library m q, Covers D u) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (D : Library m q) (s : Schedule q) (X : Tagged P bits m q (FinalTests.Memory m σ) r)
      (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexFast X ∧ FlexHard hh S s u b X ∧
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        magnitude (flexGap hh S X (vote m)) z (s.win z) := by
  obtain ⟨D,cover,low⟩ := flex_books (hh := hh) (S := S) pm pq T b C
  obtain ⟨s,peak⟩ := peak q (magnitude (flexGap hh S T (excluded D)))
  obtain ⟨hard,eq⟩ := flex_gate pm pq T s cover low
  obtain ⟨j,c,ε,yes,small,bound⟩ := flex_loss (hh := hh) pm pq room ok pr D sec fast
  refine ⟨D,s,_,j,c,ε,FinalTests.flex_fast pq fast _ s.pos,hard,yes,small,fun z k pos ↦ ?_⟩
  refine (bound z k pos).trans (add_le_add le_rfl ((peak z k pos).trans_eq ?_))
  exact congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) (eq z).symm

theorem raw_votes (b : Nat) (C : ∃ D : Library m q, Covers D u) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (D : Library m q) (s : Schedule q) (X : Phase.Private.Original P bits m (FinalTests.Memory m σ) r)
      (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawFast q X ∧ RawHard hh S s u b X ∧
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z + (multiplier D z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        magnitude (rawGap hh S X q (vote m)) z (s.win z) := by
  obtain ⟨D,cover,low⟩ := raw_books (hh := hh) (S := S) pm pq A b C
  obtain ⟨s,peak⟩ := peak q (magnitude (rawGap hh S A q (excluded D)))
  obtain ⟨hard,eq⟩ := raw_gate pm pq A s cover low
  obtain ⟨j,c,ε,yes,small,bound⟩ := raw_loss (hh := hh) pm pq room ok pr D sec out fast
  refine ⟨D,s,_,j,c,ε,FinalTests.raw_fast pq fast _ s.pos,hard,yes,small,fun z k pos ↦ ?_⟩
  refine (bound z k pos).trans (add_le_add le_rfl ((peak z k pos).trans_eq ?_))
  exact congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) (eq z).symm

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
