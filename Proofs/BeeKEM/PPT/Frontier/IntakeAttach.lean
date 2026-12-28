module

public import Proofs.BeeKEM.PPT.Frontier.IntakeRate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open RandomBits (Program)
open Lottery.AddressSampler (finite finite_preserving)
open Phase.Learning.Meter (Generator)
open Fold (bit)
open Flex.Machine (Address)

variable {Ω I J A X Y : Type}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    [Fintype I] [Fintype J]

variable {R : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    {Q h v : Nat}

theorem Merges.attach {G : Generator (Address × Nat × X)} {H : Generator R}
    {F : I → Address → Nat → X → A} {B : J → R → A} {eval : Bool → A → Y → Bool}
    (merged : Merges G H (fun d x ↦ F d x.1 x.2.1 x.2.2) B eval)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (law : G.Law ((Averaging.draw Q h).prod ((Position.draw v).prod μ))) :
    |∑ d, signed ((Averaging.draw Q h).prod ((Position.draw v).prod (μ.prod ν)))
      (fun b w ↦ eval b (F d w.1 w.2.1 w.2.2.1) w.2.2.2)| ≤
      ∑ j, 2 * (RandomBits.compile H (B j)).gap ν eval := by
  let a := Averaging.draw Q h
  let i := Position.draw v
  let mp := ((MeasurePreserving.id a).prod (measurePreserving_prodAssoc i μ ν)).comp
    (measurePreserving_prodAssoc a (i.prod μ) ν)
  refine le_trans (le_of_eq (congrArg abs ?_)) (merged.bound _ ν law)
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have eq (b : Bool) := mp.measureReal_preimage
    (Set.to_countable {w | eval b (F d w.1 w.2.1 w.2.2.1) w.2.2.2 = true}).measurableSet.nullMeasurableSet
  exact congrArg₂ (· - ·) (eq true).symm (eq false).symm

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
