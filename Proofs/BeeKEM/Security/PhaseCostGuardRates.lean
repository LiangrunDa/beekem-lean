module

public import Proofs.BeeKEM.Security.PhaseCostGuardFamily
public import Proofs.BeeKEM.Security.PhaseByKeyAuditAverage
public import Proofs.BeeKEM.Security.GrowthScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret Wide Wide.Select
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B p : Nat → Nat}

open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

section Output

variable (m q h)
    (A : Actors P bits m) (T : Derived.Actors P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)

theorem raw_adv :
    advantage m q h hh K e S (clean A) = advantage m q h hh K e S A := by
  funext z k
  simp only [advantage,Game.ki,Game.outputProb,clean,(original _).run]

theorem raw_reliable :
    Reliable m q h hh K e S (clean A) ↔ Reliable m q h hh K e S A := by
  simp only [Wide.Reliable,clean,Controller.final,(original _).run,(original _).final]

theorem raw_excess :
    Growth.rawExcess m q h hh K e S (clean A) = Growth.rawExcess m q h hh K e S A := by
  funext z k
  simp only [Growth.rawExcess,Game.advantage,Game.success,clean,(original _).run]

theorem flex_adv :
    Derived.advantage m q h hh K e S (tagged T) enc decode =
      Derived.advantage m q h hh K e S T enc decode := by
  funext z k
  simp only [Derived.advantage,Derived.ki,Batch.Path.diff,Derived.rate,Data.derivedEvent,tagged,(derived _ _).run]

theorem flex_reliable :
    Derived.Reliable m q h hh K e S (tagged T) enc decode ↔
      Derived.Reliable m q h hh K e S T enc decode := by
  simp only [Derived.Reliable,tagged,Data.derivedFinal,(derived _ _).run,(derived _ _).final]

theorem flex_excess :
    Growth.flexExcess m q h hh K e S (tagged T) enc decode =
      Growth.flexExcess m q h hh K e S T enc decode := by
  funext z k
  simp only [Growth.flexExcess,Game.advantage,Game.success,Source.compiled_run,tagged,(derived _ _).run]

end Output

open ByKey (Audit)

variable (J : Cuts q N) (U : ByKey.Tagged P bits m q h N B)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem stage_error :
    ByKey.stageError J U hh K e S f (tagged A) = ByKey.stageError J U hh K e S f A := by
  funext z k d
  simp only [ByKey.stageError,Common.Pack.Profile.error,Common.Pack.Block.ideal,tagged,flex_run]

theorem stage_miss :
    ByKey.stageMiss J U hh K e S f (tagged A) = ByKey.stageMiss J U hh K e S f A := by
  funext z k d
  simp only [ByKey.stageMiss,Common.Pack.Profile.missed,Common.Pack.Block.ideal,tagged,flex_run]

theorem stage_scored :
    ByKey.stageScored J U hh K e S f (tagged A) = ByKey.stageScored J U hh K e S f A := by
  funext z k d
  simp only [ByKey.stageScored,Common.Pack.Profile.scored,Common.Pack.Block.ideal,tagged,flex_run]

theorem audit (C : Audit bits q N) :
    Audit.averageLoss J U hh K e S f (tagged A) C = Audit.averageLoss J U hh K e S f A C := by
  unfold Audit.averageLoss Audit.loss
  rw [stage_error,stage_miss]

theorem avg_error :
    ByKey.averageError J U hh K e S f (tagged A) = ByKey.averageError J U hh K e S f A := by
  unfold ByKey.averageError
  rw [stage_error]

theorem avg_miss :
    ByKey.averageMiss J U hh K e S f (tagged A) = ByKey.averageMiss J U hh K e S f A := by
  unfold ByKey.averageMiss
  rw [stage_miss]

theorem avg_scored :
    ByKey.averageScored J U hh K e S f (tagged A) = ByKey.averageScored J U hh K e S f A := by
  unfold ByKey.averageScored
  rw [stage_scored]

end Proofs.BeeKEM.Security.Live.Phase.Guard
