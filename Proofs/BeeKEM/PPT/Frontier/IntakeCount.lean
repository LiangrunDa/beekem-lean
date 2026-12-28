module

public import Proofs.BeeKEM.PPT.Frontier.IntakeBase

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

noncomputable def signed (μ : Measure Ω) (g : Bool → Ω → Bool) :=
  μ.real {x | g true x = true} - μ.real {x | g false x = true}

noncomputable def change (g : Bool → Ω → Bool) (x : Ω) :=
  bit (g true x) - bit (g false x)

theorem sum_int (μ : Measure Ω) [IsFiniteMeasure μ] (f : I → Bool → Ω → Bool) :
    ∑ d, signed μ (f d) = ∫ x, ∑ d, change (f d) x ∂μ := by
  let a (d : I) (b : Bool) := {x | f d b x = true}
  have ok (d : I) (b : Bool) : MeasurableSet (a d b) := (Set.to_countable _).measurableSet
  have eq (d : I) (b : Bool) : (fun x ↦ bit (f d b x)) = (a d b).indicator (1 : Ω → ℝ) := by
    funext x
    simp only [a,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,bit]
  have int (d : I) (b : Bool) : Integrable (fun x ↦ bit (f d b x)) μ :=
    (eq d b).symm ▸ (integrable_const (1 : ℝ)).indicator (ok d b)
  have it (d : I) : Integrable (change (f d)) μ := (int d true).sub (int d false)
  rw [integral_finsetSum _ (fun d _ ↦ it d)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold change
  rw [integral_sub (int d true) (int d false),eq,eq,integral_indicator_one (ok _ _),
    integral_indicator_one (ok _ _)]
  rfl

theorem regroup (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Y)
    (f : I → Bool → Y → Bool) (g : J → Bool → Ω → Bool) (p : I → Ω → Y)
    (pres : ∀ d, MeasurePreserving (p d) μ ν)
    (val : ∀ x, ∑ d, change (f d) (p d x) = ∑ j, change (g j) x) :
    ∑ d, signed ν (f d) = ∑ j, signed μ (g j) := by
  have eq (d : I) : signed ν (f d) = signed μ (fun b x ↦ f d b (p d x)) := by
    unfold signed
    rw [← (pres d).measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      ← (pres d).measureReal_preimage
        (Set.to_countable {x | f d false x = true}).measurableSet.nullMeasurableSet]
    rfl
  simp_rw [eq]
  rw [sum_int,sum_int]
  exact congrArg (fun F ↦ ∫ x, F x ∂μ) (funext val)

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
