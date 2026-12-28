module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignBound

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

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq

theorem flex_bound (T : Tagged P bits m q σ r) (C : Covers D u)
    (R d : Nat) (τ : Nat → Nat → ℝ) (nn : ∀ z k, 0 ≤ τ z k) :
    ∃ E : Library m q, E.size = width D R d ∧
      ∀ z k, k ≤ q z+2 → Clear (flexScore hh S T) D u R d τ z k →
        magnitude (flexGap hh S T (excluded E)) z k ≤ scale m q d z * ENNReal.ofReal (τ z k) := by
  obtain ⟨E,sz,low⟩ := bound (flexScore hh S T) (flex_add hh S T) C pm pq R d τ nn
  refine ⟨E,sz,fun z k cap stop ↦ ?_⟩
  specialize low z k cap stop
  rw [flex_actual] at low
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal low

theorem raw_bound (A : Phase.Private.Original P bits m σ r) (C : Covers D u)
    (R d : Nat) (τ : Nat → Nat → ℝ) (nn : ∀ z k, 0 ≤ τ z k) :
    ∃ E : Library m q, E.size = width D R d ∧
      ∀ z k, k ≤ q z+2 → Clear (rawScore hh S A q) D u R d τ z k →
        magnitude (rawGap hh S A q (excluded E)) z k ≤ scale m q d z * ENNReal.ofReal (τ z k) := by
  obtain ⟨E,sz,low⟩ := bound (rawScore hh S A q) (raw_add hh S A q) C pm pq R d τ nn
  refine ⟨E,sz,fun z k cap stop ↦ ?_⟩
  specialize low z k cap stop
  rw [raw_actual] at low
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal low

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
