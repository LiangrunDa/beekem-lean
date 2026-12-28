module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareGap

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

theorem small_of_weights {W : Law m} {e : PublicEvent m} {x : Amount}
    (low : UniformSmall (mass q W e))
    (le : ∀ z k, magnitude x z k ≤ (W z k).value (e z k)) :
    UniformSmall (magnitude (fun z k ↦ x z (clipped q z k))) :=
  low.mono fun z k _ ↦ le z (clipped q z k)

variable (pr : PolyBound r)
include room ok pr

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
    (fast : FlexFast T)
include sec fast

theorem flex_isolated :
    ∃ p : Event m q,
      (∀ z k x, p z k x → eligible m q z k x) ∧
      (∀ B : Policies.Rules m q, UniformSmall (mass q (Many.flexWeights hh S T) (anyAt (covered p B)))) ∧
      Residual.Close (totalFlex hh S T)
        (fun z k ↦ Many.flexGap hh S T (anyAt p) z (clipped q z k)) := by
  obtain ⟨p,thin,close⟩ := flex_decompose (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ flex_pass pm pq room ok sec _)
  exact ⟨p,thin.1,thin.any_covered pq,close⟩

theorem flex_iff : UniformSmall (flexKI S hh T) ↔
    OftenSmall q (fun R ↦ Many.flexGap hh S T (anyAt (rest (Many.flexWeights hh S T) pq R))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (flex_slow pm pq ok.bits pr fast (fun _ ↦ flex_pass pm pq room ok sec _)).iff_often

theorem flex_small (detect : Detectable (Many.flexWeights hh S T) q) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,thin,close⟩ := flex_decompose (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ flex_pass pm pq room ok sec _)
  rw [Phase.Private.flex_eq]
  exact close.transfer (small_of_weights (detect p thin) (Many.flex_le hh S T (anyAt p)))

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (fast : RawFast q A)
include sec out fast

theorem raw_isolated :
    ∃ p : Event m q,
      (∀ z k x, p z k x → eligible m q z k x) ∧
      (∀ B : Policies.Rules m q, UniformSmall (mass q (Many.rawWeights hh S A q) (anyAt (covered p B)))) ∧
      Residual.Close (totalRaw m q h hh S A)
        (fun z k ↦ Many.rawGap hh S A q (anyAt p) z (clipped q z k)) := by
  obtain ⟨p,thin,close⟩ := raw_decompose (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ raw_pass pm pq room ok sec out _)
  exact ⟨p,thin.1,thin.any_covered pq,close⟩

theorem raw_iff : UniformSmall (rawKI S hh A q) ↔
    OftenSmall q (fun R ↦ Many.rawGap hh S A q (anyAt (rest (Many.rawWeights hh S A q) pq R))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (raw_slow pm pq ok.bits pr fast (fun _ ↦ raw_pass pm pq room ok sec out _)).iff_often

theorem raw_small (detect : Detectable (Many.rawWeights hh S A q) q) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨p,thin,close⟩ := raw_decompose (hh := hh) (S := S) pm pq ok.bits pr fast
    (fun _ ↦ raw_pass pm pq room ok sec out _)
  rw [Phase.Private.raw_eq]
  exact close.transfer (small_of_weights (detect p thin) (Many.raw_le hh S A q (anyAt p)))

end

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
