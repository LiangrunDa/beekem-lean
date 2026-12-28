module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareKI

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
    FlexAll hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
        OftenSmall q (fun R ↦ Many.flexGap hh S T (anyAt (rest (Many.flexWeights hh S T) pq R))) := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  exact ⟨fun all _ pr _ T fast ↦ (flex_iff pm pq room ok pr sec fast).mp (all pr T fast),
    fun all _ pr _ T fast ↦ (flex_iff pm pq room ok pr sec fast).mpr (all pr T fast)⟩

theorem flex_directories (all : ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
        Directories (Many.flexWeights hh S T) q) : FlexAll hh S m q := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  intro r pr σ T fast
  exact flex_small pm pq room ok pr sec fast ((all pr T fast).detectable pq)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_all :
    RawAll hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
        OftenSmall q (fun R ↦ Many.rawGap hh S A q (anyAt (rest (Many.rawWeights hh S A q) pq R))) := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  exact ⟨fun all _ pr _ A fast ↦ (raw_iff pm pq room ok pr sec out fast).mp (all pr A fast),
    fun all _ pr _ A fast ↦ (raw_iff pm pq room ok pr sec out fast).mpr (all pr A fast)⟩

theorem raw_directories (all : ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
        Directories (Many.rawWeights hh S A q) q) : RawAll hh S m q := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  intro r pr σ A fast
  exact raw_small pm pq room ok pr sec out fast ((all pr A fast).detectable pq)

end

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
