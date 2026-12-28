module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareSplitKI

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Attention (OftenSmall)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_all :
    FlexAll hh S m q ↔ ∀ r, PolyBound r →
      FlexTest hh S (CountTests.denied m q) r ∧
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
        OftenSmall q (fun R ↦ Many.flexGap hh S T
          (anyAt (clear (rest (Many.flexWeights hh S T) pq R)))) := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ (flex_ki pm pq room ok pr sec).mp (all pr),
    fun all {_} pr ↦ (flex_ki pm pq room ok pr sec).mpr (all _ pr)⟩

theorem flex_directories (good : ∀ {r : Nat → Nat}, PolyBound r →
    ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
      Directories (away (Many.flexWeights hh S T) q) q) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (CountTests.denied m q) r := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  refine ⟨fun all _ pr ↦ Padded.Direct.Multiple.flex_necessary (all pr),?_⟩
  intro only r pr σ T fast
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (flex_only pm pq room ok pr sec fast (good pr T fast)).transfer
    (flex_conflict pm pq (only r pr) fast)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_all :
    RawAll hh S m q ↔ ∀ r, PolyBound r →
      RawTest hh S (CountTests.denied m q) r ∧
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
        OftenSmall q (fun R ↦ Many.rawGap hh S A q
          (anyAt (clear (rest (Many.rawWeights hh S A q) pq R)))) := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ (raw_ki pm pq room ok pr sec out).mp (all pr),
    fun all {_} pr ↦ (raw_ki pm pq room ok pr sec out).mpr (all _ pr)⟩

theorem raw_directories (good : ∀ {r : Nat → Nat}, PolyBound r →
    ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
      Directories (away (Many.rawWeights hh S A q) q) q) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (CountTests.denied m q) r := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  refine ⟨fun all _ pr ↦ Padded.Direct.Multiple.raw_necessary (all pr),?_⟩
  intro only r pr σ A fast
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (raw_only pm pq room ok pr sec out fast (good pr A fast)).transfer
    (raw_conflict pm pq (only r pr) fast)

end

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
