module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide MeasureTheory SingleChallenge
open Varying (height positive)
open Growing.All (People)
open scoped ENNReal

variable {P : Nat → Suite} {n : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (A : Setup P (width n)) (m r d : Nat → Nat)

abbrev Environment (P : Nat → Suite) (m r d : Nat → Nat) (z : Nat) :=
  Draw (P z) (seats m z) (queries m r d z) (height (queries m r d) z)

def system (z : Nat) : Data (People (m z)) (Environment P m r d z) (P z) (n z+1) :=
  generate (seats m z) (queries m r d z) (height (queries m r d) z)
    (Varying.positive (queries m r d) z) (A.K z) (A.e z)

noncomputable def samples (z : Nat) : Measure (Environment P m r d z) :=
  draws (A.S z) (seats m z) (queries m r d z) (height (queries m r d) z)

instance (z : Nat) : IsProbabilityMeasure (samples A m r d z) := by
  unfold samples
  infer_instance

variable (f : ∀ z, Transform (Environment P m r d z) (n z+1))

noncomputable def rate (z k : Nat) (branch : Mark (m z)) (b : Bool) : ℝ :=
  ((system A m r d z).derived (f z)).game.outputProb
    (law (samples A m r d z) (uniform (n z+1)))
    (dispatch (P z) (n z) (m z) (r z) (d z) branch).player k true (fun _ ↦ b)

noncomputable def gap (z k : Nat) (branch : Mark (m z)) : ℝ :=
  rate A m r d f z k branch true - rate A m r d f z k branch false

def Frequent : Prop :=
  ∃ z₀, ∀ z ≥ z₀, ∀ k, 0 < k → k ≤ r z → ∀ (a : People (m z)) (b : Bool),
    1/8 ≤ (law (samples A m r d z) (uniform (n z+1))).real
      {ω | Branch k (r z) (d z) a b
        (play (system A m r d z) (f z) k (r z) (d z) none (fun _ ↦ true) ω)}

theorem frequent (ki : ∀ c : Marks m,
    UniformSmall (fun z k ↦ ENNReal.ofReal |gap A m r d f z k (c z)|)) :
    Frequent A m r d f := by
  obtain ⟨threshold,ok⟩ := simultaneous (X := fun z ↦ Mark (m z))
    (fun _ ↦ ⟨none⟩) (gap A m r d f) ki
  refine ⟨threshold,?_⟩
  intro z large k pos wait a b
  rw [branch_rate]
  have low := (abs_sub_le_iff.mp (ok z large k pos (some (a,b)))).2
  have half : rate A m r d f z k (some (a,b)) false = 1/4 := by
    rw [rate,curve,ite_eq_left ⟨pos,wait⟩,target]
  rw [half] at low
  change (1 : ℝ) / 8 ≤ rate A m r d f z k (some (a,b)) true
  linarith

local notation "Q" => queries m r d
local notation "H" => height (queries m r d)
local notation "positiveH" => Varying.positive (queries m r d)

theorem raw_frequent (ki : ∀ c : Marks m,
    UniformSmall (Wide.advantage (seats m) Q H positiveH A.K A.e A.S (plain P n r d c))) :
    Frequent A m r d (fun _ ↦ Data.unchanged) := by
  apply frequent
  intro c
  have eq : (fun z k ↦ ENNReal.ofReal
      |gap A m r d (fun _ ↦ Data.unchanged) z k (c z)|) =
      Wide.advantage (seats m) Q H positiveH A.K A.e A.S (plain P n r d c) := by
    funext z k
    simp only [gap,rate,Data.original]
    rfl
  rw [eq]
  exact ki c

theorem flex_frequent (ki : ∀ c : Marks m,
    UniformSmall (Derived.advantage (seats m) Q H positiveH A.K A.e A.S (derived P n r d c)
      A.enc A.decode)) :
    Frequent A m r d (fun z ↦ Derived.transform (A.enc z) (A.decode z)) :=
  frequent _ _ _ _ _ ki

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
