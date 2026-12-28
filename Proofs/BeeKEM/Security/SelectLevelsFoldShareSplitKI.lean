module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareBit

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

variable (pr : PolyBound r)
include room ok pr

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_iff (only : FlexTest hh S (CountTests.denied m q) r) (fast : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔
      OftenSmall q (fun R ↦ Many.flexGap hh S T
        (anyAt (clear (rest (Many.flexWeights hh S T) pq R)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (close_iff (flex_conflict pm pq only fast)).trans
    (flex_slow pm pq room ok pr sec fast).iff_often

theorem flex_ki :
    Binary.Universal.TaggedKI hh S m q r ↔
      FlexTest hh S (CountTests.denied m q) r ∧
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
        OftenSmall q (fun R ↦ Many.flexGap hh S T
        (anyAt (clear (rest (Many.flexWeights hh S T) pq R)))) := by
  constructor
  · intro all
    have only : FlexTest hh S (CountTests.denied m q) r := Padded.Direct.Multiple.flex_necessary all
    exact ⟨only,fun {_} T fast ↦ (flex_iff pm pq room ok pr sec only fast).mp (all T fast)⟩
  rintro ⟨only,other⟩ σ T fast
  exact (flex_iff pm pq room ok pr sec only fast).mpr (other T fast)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_iff (only : RawTest hh S (CountTests.denied m q) r) (fast : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔
      OftenSmall q (fun R ↦ Many.rawGap hh S A q
        (anyAt (clear (rest (Many.rawWeights hh S A q) pq R)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (close_iff (raw_conflict pm pq only fast)).trans
    (raw_slow pm pq room ok pr sec out fast).iff_often

theorem raw_ki :
    Binary.Universal.PlainKI hh S m q r ↔
      RawTest hh S (CountTests.denied m q) r ∧
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
        OftenSmall q (fun R ↦ Many.rawGap hh S A q
        (anyAt (clear (rest (Many.rawWeights hh S A q) pq R)))) := by
  constructor
  · intro all
    have only : RawTest hh S (CountTests.denied m q) r := Padded.Direct.Multiple.raw_necessary all
    exact ⟨only,fun {_} A fast ↦ (raw_iff pm pq room ok pr sec out only fast).mp (all A fast)⟩
  rintro ⟨only,other⟩ σ A fast
  exact (raw_iff pm pq room ok pr sec out only fast).mpr (other A fast)

end

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
