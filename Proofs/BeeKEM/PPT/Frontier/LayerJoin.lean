module

public import Proofs.BeeKEM.PPT.Frontier.LayerCells
public import Proofs.BeeKEM.PPT.Frontier.LayerSmall
public import Proofs.BeeKEM.PPT.Frontier.LayerSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal

namespace Layers

open Phase.Private (fix flexPlayer rawPlayer totalRaw totalFlex)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}
    (G : Plans m q h L r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem loss_poly (pq : PolyBound q) (pl : PolyBound L) (ph : PolyBound h) :
    PolyBound (fun z ↦ loss (q z) (L z) (h z)) :=
  let n := pq.add (PolyBound.const 1)
  ((PolyBound.const 2).mul ((n.mul pl).mul n)).mul ph

noncomputable def flexOmit (T : Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a : Fin (Phase.Private.count r z) ↦
    ∑ i, diff (((G z k).groups a i).missedRate (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T a.val z) i (S.S z))

theorem flex_average (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, ((G z k).groups a i).flexSum (hh z) (S.fill z) k
        (flexPlayer T a.val z) (S.pad z) i (S.enc z) (S.S z)) =
      (loss (q z) (L z) (h z) : ℝ) * flexGain S (flexPlan G hh S T) z k := by
  let D := flexPlan G hh S T z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (h z)
  let μ := Flex.tapes w (bits z) (h z) (Wide.count (m z) (q z) (h z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (L z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let Y := (G z k).groups a i
    Levels.flexDelta (Y.profile v) (judge Y.part k i v) (hh z) (S.fill z) k
      (flexPlayer T a.val z) (S.pad z) i j b (S.enc z) (S.S z)
  exact average (Phase.Private.positive r z) f _ (Trials.pair D.keys (Batch.hkr μ) D.cipher
    (Batch.cpa μ))

noncomputable def rawOmit (A : Phase.Private.Original P bits m σ r) : Amount :=
  fun z k ↦ mean fun a : Fin (Phase.Private.count r z) ↦
    ∑ i, diff (((G z k).groups a i).missedRate (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A a.val z) i (S.S z))

theorem raw_average (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, ((G z k).groups a i).rawSum (hh z) (S.e z) (S.fill z) k
        (rawPlayer q A a.val z) (S.pad z) i (S.S z)) =
      (loss (q z) (L z) (h z) : ℝ) * rawGain S (rawPlan G hh S A) z k := by
  let D := rawPlan G hh S A z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (h z)
  let μ := Raw.tapes w (bits z) (h z) (Wide.count (m z) (q z) (h z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (v : Fin (L z))
      (j : Wide.Slot (q z)) (b : Bool) ↦
    let Y := (G z k).groups a i
    Levels.rawDelta (Y.profile v) (judge Y.part k i v) (hh z) (S.e z) (S.fill z) k
      (rawPlayer q A a.val z) (S.pad z) i j b (S.S z)
  exact average (Phase.Private.positive r z) f _ (Trials.triple D.keys (Batch.hkr μ) D.cipher
    (Batch.cpa μ) D.output (Wave.outputGame (S.S z).root (S.e z)
      (Raw.side w (bits z) (h z) (Wide.count (m z) (q z) (h z)))))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)
include room

theorem flex_difference (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k - flexOmit G hh S T z k =
      (loss (q z) (L z) (h z) : ℝ) * flexGain S (flexPlan G hh S T) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [← flex_average, totalFlex, Phase.Randomize.avg, flexOmit]
  simp only [mean, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Residual.flexTotal, Groups.flex_all_missing (A := flexPlayer T a.val z) ((G z k).groups a)
    (Actor.tagged_limit (fix T a.val) z) (room z) (S.fill z) (S.pad z) (S.consistent z)
    (S.enc z) (S.decode z) (S.independent z) ((G z k).deep a)
    (S.parse z) (S.uniformKey z), add_sub_cancel_right]

theorem raw_difference (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    totalRaw m q h hh S A z k - rawOmit G hh S A z k =
      (loss (q z) (L z) (h z) : ℝ) * rawGain S (rawPlan G hh S A) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [← raw_average, totalRaw, Phase.Randomize.avg, rawOmit]
  simp only [mean, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Residual.rawTotal, Groups.raw_all_missing (B := rawPlayer q A a.val z) ((G z k).groups a)
    (room z) (S.fill z) (S.pad z) (S.consistent z)
    (S.independent z) ((G z k).deep a)
    (Actor.originals_limit q (fix A a.val) z), add_sub_cancel_right]

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
