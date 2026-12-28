module

public import Proofs.BeeKEM.Security.PhasePrivateWindowExtra

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

namespace Extra

variable (s : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem raw_total (q : Nat → Nat) :
    totalRaw m q h hh S (expand s A) = totalRaw m q h hh S A := by
  funext z k
  unfold totalRaw Randomize.avg Residual.rawTotal
  rw [split]
  simp only [raw_play,mean_const (positive s z)]

theorem flex_total :
    totalFlex hh S (expand s T) = totalFlex hh S T := by
  funext z k
  unfold totalFlex Randomize.avg Residual.flexTotal
  rw [split]
  simp only [flex_play,mean_const (positive s z)]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_ki (q : Nat → Nat) : rawKI S hh (expand s A) q = rawKI S hh A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_eq,raw_eq,raw_total]

theorem flex_ki : flexKI S hh (expand s T) = flexKI S hh T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_eq,flex_eq,flex_total]

end Extra

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
