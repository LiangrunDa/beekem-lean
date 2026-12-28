module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudBound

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

open Cutoff (vote)
open Pinned (Precise)
variable {p : Nat → Test m q}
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

def FlexPrecision (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Nat → Test m q) (r : Nat → Nat) :=
  ∀ (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
      FlexHard hh S s (p b) b T → Precise s a (magnitude (flexGap hh S T (vote m)))

theorem flex_fixed (pr : PolyBound r) (one : Immediate.FlexCheck S m (expanded m q))
    (C : ∀ b, ∃ D : Library m q, Covers D (p b)) :
    Binary.Universal.TaggedKI hh S m q r ↔ FlexPrecision hh S p r := by
  constructor
  · intro all s a
    refine ⟨a,le_rfl,?_⟩
    intro σ T fast hard
    obtain ⟨l,low⟩ := (all T fast).schedule s.win s.pos a
    exact ⟨l,fun z hz ↦ by rw [← hard.rate]; exact low z hz⟩
  intro pass σ T fast
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  choose D cover low using fun b ↦ flex_books (hh := hh) (S := S) pm pq T b (C b)
  refine Pinned.approximate (r := fun b ↦ flexGap hh S T (excluded (D b)))
    (fun b ↦ Many.flex_near pm pq room pb pr one fast (D b)) ?_
  intro s a
  obtain ⟨b,_,check⟩ := pass s a
  obtain ⟨hard,same⟩ := flex_gate pm pq T s (cover b) (low b)
  obtain ⟨l,small⟩ := check _ (FinalTests.flex_fast pq fast _ s.pos) hard
  exact ⟨b,l,fun z hz ↦ by simpa only [magnitude,same] using small z hz⟩

theorem flex_test (C : ∀ b, ∃ D : Library m q, Covers D (p b))
    (one : Immediate.FlexCheck S m (expanded m q)) :
    Target.FlexTest hh S m q ↔ ∀ r, PolyBound r → FlexPrecision hh S p r := by
  rw [← Target.flex_ki_iff pm pb pq]
  exact ⟨fun all _ pr ↦ (flex_fixed pm pq room pb pr one C).mp (all pr),
    fun pass _ pr ↦ (flex_fixed pm pq room pb pr one C).mpr (pass _ pr)⟩

def RawPrecision (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Nat → Test m q) (r : Nat → Nat) :=
  ∀ (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
      RawHard hh S s (p b) b A → Precise s a (magnitude (rawGap hh S A q (vote m)))

theorem raw_fixed (pr : PolyBound r) (one : Immediate.RawCheck S m (expanded m q))
    (C : ∀ b, ∃ D : Library m q, Covers D (p b)) :
    Binary.Universal.PlainKI hh S m q r ↔ RawPrecision hh S p r := by
  constructor
  · intro all s a
    refine ⟨a,le_rfl,?_⟩
    intro σ A fast hard
    obtain ⟨l,low⟩ := (all A fast).schedule s.win s.pos a
    exact ⟨l,fun z hz ↦ by rw [← hard.rate]; exact low z hz⟩
  intro pass σ A fast
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  choose D cover low using fun b ↦ raw_books (hh := hh) (S := S) pm pq A b (C b)
  refine Pinned.approximate (r := fun b ↦ rawGap hh S A q (excluded (D b)))
    (fun b ↦ Many.raw_near pm pq room pb pr one fast (D b)) ?_
  intro s a
  obtain ⟨b,_,check⟩ := pass s a
  obtain ⟨hard,same⟩ := raw_gate pm pq A s (cover b) (low b)
  obtain ⟨l,small⟩ := check _ (FinalTests.raw_fast pq fast _ s.pos) hard
  exact ⟨b,l,fun z hz ↦ by simpa only [magnitude,same] using small z hz⟩

theorem raw_test (C : ∀ b, ∃ D : Library m q, Covers D (p b))
    (one : Immediate.RawCheck S m (expanded m q)) :
    Target.RawTest hh S m q ↔ ∀ r, PolyBound r → RawPrecision hh S p r := by
  rw [← Target.raw_ki_iff pm pb pq]
  exact ⟨fun all _ pr ↦ (raw_fixed pm pq room pb pr one C).mp (all pr),
    fun pass _ pr ↦ (raw_fixed pm pq room pb pr one C).mpr (pass _ pr)⟩

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
