module

public import Proofs.BeeKEM.Security.SelectLevelsDerivedCode
public import Proofs.BeeKEM.Security.SelectLevelsOriginalCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Averaging

theorem Sampler.prob_fix_bit {X : Type*} (s : Sampler X) (H : X → Bool → ℝ) (b : Bool) :
    s.prob (fun d _ ↦ H d b) b = s.prob H b := by
  unfold Sampler.prob uniform
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  generalize (s.table j).slot _ _ l = z
  cases z <;> rfl

end Proofs.BeeKEM.Security.Averaging

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Select.Meter (Classifier)
open Select.Meter.Actor (Code Tagged fixed fixed_fits select)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
open Flex.Machine (target answer)
open Wave.Machine (receive)

variable {L p u : Nat} {σ : Type}

variable (G : Groups m q L) (c : Classifier G.part) (hh : 0 < h)
    (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (B : Code P m n σ)
    (pad : Bits n) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

local notation "W" => Plain.supply S n m q h
local notation "N" => count m q h
local notation "Q" => L*(i.val+1)
local notation "J" => places G i

section Flex

local notation "V" => flexViews G c hh enc fill k A pad i

theorem flex_hkr :
    Flex.Machine.keyGame W Q (DerivedCode.keys J V) =
      (Trials.compile (G.flexKeys hh enc fill k (select A) pad i)).prob
        (Batch.hkr (Flex.tapes W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  simp only [Flex.Machine.keyGame,DerivedCode.keys_value]
  let f := G.flexKeys hh enc fill k (select A) pad i
  exact Trials.run_law (Flex.tapes W n h N (N+1)) f (fun r a w l ↦ (f r a w l).run)
    (Batch.hkr (Flex.tapes W n h N)) (fun _ _ _ _ _ ↦ rfl) b

theorem flex_cpa :
    Flex.Machine.encGame W Q (DerivedCode.cipher J V) =
      (Trials.compile (G.flexCipher hh enc fill k (select A) pad i)).prob
        (Batch.cpa (Flex.tapes W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  simp only [Flex.Machine.encGame,DerivedCode.cipher_value]
  let f := G.flexCipher hh enc fill k (select A) pad i
  exact Trials.run_law (Flex.tapes W n h N N) f (fun r a w l ↦ (f r a w l).run)
    (Batch.cpa (Flex.tapes W n h N)) (fun _ _ _ _ _ ↦ rfl) b

end Flex

section Raw

local notation "V" => rawViews G c hh e fill k B pad i

theorem raw_hkr :
    Raw.Machine.keyGame W Q (OriginalCode.keys J V) =
      (Trials.compile (G.rawKeys hh e fill k (B.player (q+1)) pad i)).prob
        (Batch.hkr (Raw.tapes W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  simp only [Raw.Machine.keyGame,OriginalCode.keys_value]
  let f := G.rawKeys hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law (Raw.tapes W n h N N) f (fun r a w l ↦ (f r a w l).run)
    (Batch.hkr (Raw.tapes W n h N)) (fun _ _ _ _ _ ↦ rfl) b

theorem raw_cpa :
    Raw.Machine.encGame W Q (OriginalCode.cipher J V) =
      (Trials.compile (G.rawCipher hh e fill k (B.player (q+1)) pad i)).prob
        (Batch.cpa (Raw.tapes W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  simp only [Raw.Machine.encGame,OriginalCode.cipher_value]
  let f := G.rawCipher hh e fill k (B.player (q+1)) pad i
  exact Trials.run_law (Raw.tapes W n h N N) f (fun r a w l ↦ (f r a w l).run)
    (Batch.cpa (Raw.tapes W n h N)) (fun _ _ _ _ _ ↦ rfl) b

theorem raw_root :
    Raw.Machine.outGame W Q e (OriginalCode.output J V) =
      (Trials.compile (G.rawOutput hh e fill k (B.player (q+1)) pad i)).prob
        (Wave.outputGame S.root e (Raw.side W n h N)) := by
  have : Countable (Plain.Reserve P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Plain.Reserve P n m q h) := by infer_instance
  funext b
  let _ : MeasurableSpace (Plain.Reserve P n m q h) := inferInstance
  let law := Batch.Root.outputLaw S.root e b
  let side := Raw.side W n h N
  have : IsProbabilityMeasure law := by unfold law Batch.Root.outputLaw; infer_instance
  have : IsProbabilityMeasure side := by unfold side; infer_instance
  let f := G.rawOutput hh e fill k (B.player (q+1)) pad i
  let test := fun (j : Fin (L*(i.val+1))) w (l : Fin h)
    (y : Batch.Root.Output P n × Groups.RootTape P n m q h) ↦ combine f j w l y.1 y.2
  let E := {x : Flex.Machine.Address × Batch.Root.Output P n × Groups.RootTape P n m q h | Trials.eval L (i.val+1) h x.1 (fun j w l ↦ test j w l x.2) = true}
  have swap := (measurePreserving_prodAssoc (Averaging.draw Q h) law side).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id side)).comp
      ((measurePreserving_prodAssoc law (Averaging.draw Q h) side).symm _))
  simp only [Raw.Machine.outGame,Wave.outputGame,OriginalCode.output_value]
  refine (swap.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans ?_
  refine (Trials.run_law (law.prod side) f (fun r a w l _ x ↦ f r a w l x.1 x.2)
    (fun d _ ↦ Wave.outputGame S.root e side d b) (fun _ _ _ _ _ ↦ rfl) b).trans ?_
  exact Averaging.Sampler.prob_fix_bit (Trials.compile f) (Wave.outputGame S.root e side) b

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
