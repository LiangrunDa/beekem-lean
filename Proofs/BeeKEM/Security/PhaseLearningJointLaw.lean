module

public import Proofs.BeeKEM.Security.PhaseLearningJointPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite)

variable {P : Suite} {m q h k n w Q : Nat}

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

theorem joint_prefix (lim : ∀ t, Game.QueryBound (A t) Q)
    (x y : Coins (Draw P m q h) (Bits n)) (prior : Before Q x y) :
    run k G f A x = run k G f A y := by
  funext b
  have le := (lim (Derived.tags x.1)).hybrid (G.derived f).game k (fun _ ↦ b) x
  have eq := ((G.derived f).run_prefix (A (Derived.tags x.1)) k (fun _ ↦ b)
    (x := x) (y := y) ⟨prior.1,fun i hi ↦ prior.2 i (hi.trans_le le)⟩).1
  simp only [run]
  rw [eq,prior.1]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem joint_law {S : Sources P Unit} {X : Fin w → Draw P m q h}
    (source : MeasurePreserving X (finite (Fin w)) (draws S m q h))
    (lim : ∀ t, Game.QueryBound (A t) Q) :
    SameLaw (draws S m q h) (run k G f A)
      (fun i : Seed n w Q ↦ run k G f A (sample X i)) :=
  same_law source _ (joint_prefix k G f A lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
