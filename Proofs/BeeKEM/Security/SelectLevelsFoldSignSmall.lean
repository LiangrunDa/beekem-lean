module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignGap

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

open Pinned (Precise)

def Light (F : Score m) (q : Nat → Nat) (a : Nat) :=
  ∃ (D : Library m q) (u : Test m q) (R d : Nat) (τ : Nat → Nat → ℝ) (l : Nat),
    Covers D u ∧ (∀ z k, 0 ≤ τ z k) ∧ ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
      Clear F D u R d τ z k ∧ (z : ℝ≥0∞)^a * (scale m q d z * ENNReal.ofReal (τ z k)) ≤ 1

def Bounded (F : Score m) (q : Nat → Nat) := ∀ a, Light F q a

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits)
include pm pq room pb

variable (pr : PolyBound r)
include pr

theorem flex_small (one : Immediate.FlexCheck S m (expanded m q))
    (fast : FlexFast T) (few : Bounded (flexScore hh S T) q) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have each (a : Nat) : ∃ E : Library m q,
      ∀ s : Schedule q, Precise s a (magnitude (flexGap hh S T (excluded E))) := by
    obtain ⟨D,u,R,d,τ,l,C,nn,all⟩ := few a
    obtain ⟨E,_,low⟩ := flex_bound (hh := hh) (S := S) pm pq T C R d τ nn
    refine ⟨E,fun s ↦ ⟨l,fun z hz ↦ ?_⟩⟩
    obtain ⟨yes,small⟩ := all z hz _ (s.pos z) (s.cap z)
    exact (mul_le_mul_right (low z _ (s.cap z) yes) _).trans small
  choose E low using each
  rw [Phase.Private.flex_eq]
  exact Pinned.approximate (r := fun a ↦ flexGap hh S T (excluded (E a)))
    (fun a ↦ Many.flex_near pm pq room pb pr one fast (E a))
    (fun s a ↦ ⟨a,low a s⟩)

theorem raw_small (one : Immediate.RawCheck S m (expanded m q))
    (fast : RawFast q A) (few : Bounded (rawScore hh S A q) q) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have each (a : Nat) : ∃ E : Library m q,
      ∀ s : Schedule q, Precise s a (magnitude (rawGap hh S A q (excluded E))) := by
    obtain ⟨D,u,R,d,τ,l,C,nn,all⟩ := few a
    obtain ⟨E,_,low⟩ := raw_bound (hh := hh) (S := S) pm pq A C R d τ nn
    refine ⟨E,fun s ↦ ⟨l,fun z hz ↦ ?_⟩⟩
    obtain ⟨yes,small⟩ := all z hz _ (s.pos z) (s.cap z)
    exact (mul_le_mul_right (low z _ (s.cap z) yes) _).trans small
  choose E low using each
  rw [Phase.Private.raw_eq]
  exact Pinned.approximate (r := fun a ↦ rawGap hh S A q (excluded (E a)))
    (fun a ↦ Many.raw_near pm pq room pb pr one fast (E a))
    (fun s a ↦ ⟨a,low a s⟩)

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
