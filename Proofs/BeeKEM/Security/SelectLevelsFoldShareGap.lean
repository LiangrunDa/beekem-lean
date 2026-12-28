module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharePass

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

open Attention (SlowClose slowClose)

variable (pb : PolyBound bits) (pr : PolyBound r)
include pb pr

section
variable (fast : FlexFast T)
    (checks : ∀ b, Transfer.FlexPass hh S (condition pq (rules pm pq
      (book (Many.flexWeights hh S T) pq b))))
include fast checks

theorem flex_slow : SlowClose q (totalFlex hh S T)
    (fun R ↦ Many.flexGap hh S T (anyAt (rest (Many.flexWeights hh S T) pq R))) := by
  apply slowClose _ (fun _ _ _ ↦ rfl)
  intro b
  let B := book (Many.flexWeights hh S T) pq b
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = anyAt (missedBy B) := by
    rw [any_missed]
    exact excluded pq (rules pm pq B)
  have close := Transfer.flex_transfer pm pq pr pb _ (checks b) fast
  rw [eq] at close
  exact close

theorem flex_decompose :
    ∃ p : Event m q, Diffuse (Many.flexWeights hh S T) p ∧
      Residual.Close (totalFlex hh S T)
        (fun z k ↦ Many.flexGap hh S T (anyAt p) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (flex_slow pm pq pb pr fast checks).some
  exact ⟨_,diffuse_rest _ pq grow.2.2,close⟩

end

section
variable (fast : RawFast q A)
    (checks : ∀ b, Transfer.RawPass hh S (condition pq (rules pm pq
      (book (Many.rawWeights hh S A q) pq b))))
include fast checks

theorem raw_slow : SlowClose q (totalRaw m q h hh S A)
    (fun R ↦ Many.rawGap hh S A q (anyAt (rest (Many.rawWeights hh S A q) pq R))) := by
  apply slowClose _ (fun _ _ _ ↦ rfl)
  intro b
  let B := book (Many.rawWeights hh S A q) pq b
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = anyAt (missedBy B) := by
    rw [any_missed]
    exact excluded pq (rules pm pq B)
  have close := Transfer.raw_transfer pm pq pr pb _ (checks b) fast
  rw [eq] at close
  exact close

theorem raw_decompose :
    ∃ p : Event m q, Diffuse (Many.rawWeights hh S A q) p ∧
      Residual.Close (totalRaw m q h hh S A)
        (fun z k ↦ Many.rawGap hh S A q (anyAt p) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (raw_slow pm pq pb pr fast checks).some
  exact ⟨_,diffuse_rest _ pq grow.2.2,close⟩

end

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
