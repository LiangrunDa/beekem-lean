module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackCriterion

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

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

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

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q r : Nat → Nat) :=
  ∀ (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
      Isolated.FlexHard hh S s (high m q b) b T → Criterion (flexScore hh S T) q

theorem flex_fixed (pr : PolyBound r) (one : Immediate.FlexCheck S m (expanded m q)) :
    Binary.Universal.TaggedKI hh S m q r ↔ FlexCheck hh S m q r := by
  constructor
  · intro all s a
    refine ⟨a,le_rfl,?_⟩
    intro σ T fast _
    have tiny := flex_tiny pm pq (width_poly (book pm pq a) pm pq 0 1) all fast
    exact (of_tiny (H := fun _ ↦ ∅) (d := 1) tiny).criterion pm pq (book_covers pm pq a)
      (fun _ ↦ by simp)
  intro pass
  apply (Signed.flex_fixed pm pq room pb pr one).mpr
  intro s a
  obtain ⟨b,ge,low⟩ := pass s a
  refine ⟨b,ge,?_⟩
  intro σ T fast hard _
  have good := flex_small pm pq room pb pr one fast (low T fast hard)
  obtain ⟨l,small⟩ := good.schedule s.win s.pos a
  exact ⟨l,fun z hz ↦ by rw [← hard.rate]; exact small z hz⟩

theorem flex_test (one : Immediate.FlexCheck S m (expanded m q)) :
    Target.FlexTest hh S m q ↔ ∀ r, PolyBound r → FlexCheck hh S m q r := by
  rw [← Target.flex_ki_iff pm pb pq]
  exact ⟨fun all _ pr ↦ (flex_fixed pm pq room pb pr one).mp (all pr),
    fun pass _ pr ↦ (flex_fixed pm pq room pb pr one).mpr (pass _ pr)⟩

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q r : Nat → Nat) :=
  ∀ (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
      Isolated.RawHard hh S s (high m q b) b A → Criterion (rawScore hh S A q) q

theorem raw_fixed (pr : PolyBound r) (one : Immediate.RawCheck S m (expanded m q)) :
    Binary.Universal.PlainKI hh S m q r ↔ RawCheck hh S m q r := by
  constructor
  · intro all s a
    refine ⟨a,le_rfl,?_⟩
    intro σ A fast _
    have tiny := raw_tiny pm pq (width_poly (book pm pq a) pm pq 0 1) all fast
    exact (of_tiny (H := fun _ ↦ ∅) (d := 1) tiny).criterion pm pq (book_covers pm pq a)
      (fun _ ↦ by simp)
  intro pass
  apply (Signed.raw_fixed pm pq room pb pr one).mpr
  intro s a
  obtain ⟨b,ge,low⟩ := pass s a
  refine ⟨b,ge,?_⟩
  intro σ A fast hard _
  have good := raw_small pm pq room pb pr one fast (low A fast hard)
  obtain ⟨l,small⟩ := good.schedule s.win s.pos a
  exact ⟨l,fun z hz ↦ by rw [← hard.rate]; exact small z hz⟩

theorem raw_test (one : Immediate.RawCheck S m (expanded m q)) :
    Target.RawTest hh S m q ↔ ∀ r, PolyBound r → RawCheck hh S m q r := by
  rw [← Target.raw_ki_iff pm pb pq]
  exact ⟨fun all _ pr ↦ (raw_fixed pm pq room pb pr one).mp (all pr),
    fun pass _ pr ↦ (raw_fixed pm pq room pb pr one).mpr (pass _ pr)⟩

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
