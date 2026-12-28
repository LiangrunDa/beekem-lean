module

public import Proofs.BeeKEM.Security.PhaseLearningSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite)
open Pack.Block (ideal)

variable {P : Suite} {m q h k n w Q : Nat}

section Label

variable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {run : Coins Ω (Bits n) → Transcript (User m)}
    {train : Seed n w Q → Transcript (User m)}

theorem SameLaw.representative (eq : SameLaw μ run train) (q : Nat) :
    Representative q (law μ (uniform n)) run train := by
  intro label
  have h := eq {v | profile q v = label}
  rw [← rate_eq]
  simpa only [Set.preimage_ofPred_eq,decide_eq_true_eq] using h

end Label

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

theorem ideal_prefix (lim : ∀ t, Game.QueryBound (A t) Q)
    (x y : Coins (Draw P m q h) (Bits n)) (prior : Before Q x y) :
    ideal k G f A x = ideal k G f A y := by
  have le := (lim (Derived.tags x.1)).hybrid (G.derived f).game k (fun _ ↦ false) x
  have eq := ((G.derived f).run_prefix (A (Derived.tags x.1)) k (fun _ ↦ false)
    (x := x) (y := y) ⟨prior.1,fun i hi ↦ prior.2 i (hi.trans_le le)⟩).1
  unfold ideal
  rw [eq,prior.1]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem record_law {S : Sources P Unit} {X : Fin w → Draw P m q h}
    (source : MeasurePreserving X (finite (Fin w)) (draws S m q h))
    (lim : ∀ t, Game.QueryBound (A t) Q) :
    SameLaw (draws S m q h) (ideal k G f A)
      (fun i : Seed n w Q ↦ ideal k G f A (sample X i)) :=
  same_law source _ (ideal_prefix k G f A lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning
