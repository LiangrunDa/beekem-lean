module

public import Proofs.BeeKEM.PPT.Frontier.MovingSheet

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

namespace Moving

open Phase.Private (fix flexPlayer rawPlayer totalRaw totalFlex)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}
    (G : Plans m q L r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

open Layers (loss flexGain rawGain average)

theorem flex_average (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, (batch G h z k a i).flexSum (hh z) (S.fill z) k (S.pad z) i
        (S.S z) (flexPlayer T a.val z) (S.enc z)) =
      (loss (q z) (size L h z) (h z) : ℝ) * flexGain S (flexPlan G hh S T) z k := by
  let D := flexPlan G hh S T z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (h z)
  let μ := Flex.tapes w (bits z) (h z) (Wide.count (m z) (q z) (h z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (size L h z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let Y := batch G h z k a i
    Adaptive.flexGap (Y.policy v) (Y.depth v) (Y.test v) (hh z) (S.fill z) k (S.pad z)
      i j b (flexPlayer T a.val z) (S.enc z) (S.S z)
  exact average (Phase.Private.positive r z) f _ (Trials.pair D.keys (Batch.hkr μ) D.cipher
    (Batch.cpa μ))

theorem raw_average (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, (batch G h z k a i).rawSum (hh z) (S.fill z) k (S.pad z) i
        (S.S z) (rawPlayer q A a.val z) (S.e z)) =
      (loss (q z) (size L h z) (h z) : ℝ) * rawGain S (rawPlan G hh S A) z k := by
  let D := rawPlan G hh S A z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (h z)
  let μ := Raw.tapes w (bits z) (h z) (Wide.count (m z) (q z) (h z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (size L h z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let Y := batch G h z k a i
    Adaptive.rawGap (Y.policy v) (Y.depth v) (Y.test v) (hh z) (S.fill z) k (S.pad z)
      i j b (S.e z) (rawPlayer q A a.val z) (S.S z)
  exact average (Phase.Private.positive r z) f _ (Trials.triple D.keys (Batch.hkr μ) D.cipher
    (Batch.cpa μ) D.output (Wave.outputGame (S.S z).root (S.e z)
      (Raw.side w (bits z) (h z) (Wide.count (m z) (q z) (h z)))))

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
