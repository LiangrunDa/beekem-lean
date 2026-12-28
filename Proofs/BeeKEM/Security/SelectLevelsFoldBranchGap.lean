module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchLoss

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

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {τ : Nat → Nat → ℝ≥0∞}

def Good (W : Law m) (u : Test m q) (R d : Nat) (τ : Nat → Nat → ℝ≥0∞) (z k : Nat) :=
  ∀ i, ¬ Deep W u R d τ z k i

include pm pq

theorem flex_bound (T : Tagged P bits m q σ r) (C : Covers D u)
    (R d : Nat) (τ : Nat → Nat → ℝ≥0∞) :
    ∃ E : Library m q, ∀ z k, 1 ≤ k → k ≤ q z+2 → Good (flexWeights hh S T) u R d τ z k →
      magnitude (flexGap hh S T (excluded E)) z k ≤ scale m q d z * τ z k := by
  obtain ⟨pack,low⟩ := small_losses (flexWeights hh S T) u R d τ
  refine ⟨D.append (library pack pm pq R),fun z k pos cap stop ↦ ?_⟩
  exact (flex_le hh S T _ z k).trans ((flex_mono hh S T (sub C pack pm pq R) pos cap).trans
    (low z k stop))

theorem raw_bound (A : Phase.Private.Original P bits m σ r) (C : Covers D u)
    (R d : Nat) (τ : Nat → Nat → ℝ≥0∞) :
    ∃ E : Library m q, ∀ z k, 1 ≤ k → k ≤ q z+2 → Good (rawWeights hh S A q) u R d τ z k →
      magnitude (rawGap hh S A q (excluded E)) z k ≤ scale m q d z * τ z k := by
  obtain ⟨pack,low⟩ := small_losses (rawWeights hh S A q) u R d τ
  refine ⟨D.append (library pack pm pq R),fun z k pos cap stop ↦ ?_⟩
  exact (raw_le hh S A q _ z k).trans ((raw_mono hh S A q (sub C pack pm pq R) pos cap).trans
    (low z k stop))

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
