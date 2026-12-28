module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedRest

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
open Cuts (Full price)
open Separator

namespace Paid

variable {W : Law m} {u : Event m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Attention (SlowClose slowClose)

variable (pr : PolyBound r) (E : Extra m q)
include room ok pr

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
    (fast : FlexFast T)
include sec fast

theorem flex_slow : SlowClose q
    (fun z k ↦ totalFlex hh S T z k - Many.flexGap hh S T (Wallet.conflict m q) z (clipped q z k))
    (fun R ↦ Many.flexGap hh S T (anyAt (remainder pm pq (Many.flexWeights hh S T) E R))) := by
  apply slowClose _ (fun _ _ _ ↦ rfl)
  intro b
  let B := enlarged pm pq (Many.flexWeights hh S T) E b
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = anyAt (missedBy B) := by
    rw [any_missed]
    exact excluded pq (rules pm pq B)
  have close := Transfer.flex_transfer (hh := hh) pm pq pr ok.bits _
    (Share.flex_pass pm pq room ok sec B) fast
  rw [eq] at close
  exact Wallet.remove close (fun z k ↦ Wallet.flex_split B T z (clipped q z k))

theorem flex_isolate (E : Extra m q) :
    ∃ R, Growing R ∧ Diffuse (Many.flexWeights hh S T) (remainder pm pq (Many.flexWeights hh S T) E R) ∧
      Residual.Close (fun z k ↦ totalFlex hh S T z k - Many.flexGap hh S T (Wallet.conflict m q) z (clipped q z k))
        (fun z k ↦ Many.flexGap hh S T
          (anyAt (remainder pm pq (Many.flexWeights hh S T) E R)) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (flex_slow (hh := hh) pm pq room ok pr E sec fast).some
  exact ⟨R,grow,diffuse pm pq grow.2.2,close⟩

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (fast : RawFast q A)
include sec out fast

theorem raw_slow : SlowClose q
    (fun z k ↦ totalRaw m q h hh S A z k - Many.rawGap hh S A q (Wallet.conflict m q) z (clipped q z k))
    (fun R ↦ Many.rawGap hh S A q (anyAt (remainder pm pq (Many.rawWeights hh S A q) E R))) := by
  apply slowClose _ (fun _ _ _ ↦ rfl)
  intro b
  let B := enlarged pm pq (Many.rawWeights hh S A q) E b
  have eq : Transfer.excluded (condition pq (rules pm pq B)) = anyAt (missedBy B) := by
    rw [any_missed]
    exact excluded pq (rules pm pq B)
  have close := Transfer.raw_transfer (hh := hh) pm pq pr ok.bits _
    (Share.raw_pass pm pq room ok sec out B) fast
  rw [eq] at close
  exact Wallet.remove close (fun z k ↦ Wallet.raw_split B A z (clipped q z k))

theorem raw_isolate (E : Extra m q) :
    ∃ R, Growing R ∧ Diffuse (Many.rawWeights hh S A q) (remainder pm pq (Many.rawWeights hh S A q) E R) ∧
      Residual.Close (fun z k ↦ totalRaw m q h hh S A z k - Many.rawGap hh S A q (Wallet.conflict m q) z (clipped q z k))
        (fun z k ↦ Many.rawGap hh S A q
          (anyAt (remainder pm pq (Many.rawWeights hh S A q) E R)) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (raw_slow (hh := hh) pm pq room ok pr E sec out fast).some
  exact ⟨R,grow,diffuse pm pq grow.2.2,close⟩

end

end Paid

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
