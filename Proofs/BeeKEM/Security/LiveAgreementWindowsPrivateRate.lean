module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateChance
public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateDelivery
public import Proofs.BeeKEM.Security.PhasePrivateMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

namespace PrivateCircle

open Phase.Private (rawGame rawActor flexGame flexActor protocol)
open Sampling.Circle (width queries fees)
open Growing.All (People)
open Lottery.AddressSampler (rank encode_value)

variable {n t d : Nat → Nat}

open scoped ENNReal

noncomputable def target (t : Nat → Nat) (z k : Nat) : ℝ :=
  if 0 < k ∧ k ≤ t z then 1/4 else 0

structure Curve (t : Nat → Nat) (rate : Nat → Nat → ℝ) : Prop where
  tight : UniformSmall (fun z k ↦ ENNReal.ofReal |rate z k - target t z k|)
  positive : ∃ z₀, ∀ z ≥ z₀, ∀ k, 0 < k → k ≤ t z → 1/8 ≤ rate z k

theorem curve {rate : Nat → Nat → ℝ}
    (tight : UniformSmall (fun z k ↦ ENNReal.ofReal |rate z k - target t z k|)) :
    Curve t rate := by
  obtain ⟨z₀,all⟩ := Sampling.Circle.simultaneous (X := fun _ ↦ Unit)
    (fun _ ↦ inferInstance) (fun z k _ ↦ rate z k - target t z k) (fun _ ↦ tight)
  refine ⟨tight,z₀,fun z big k pos small ↦ ?_⟩
  have lo := (abs_le.mp (all z big k pos ())).1
  rw [target,ite_eq_left ⟨pos,small⟩] at lo
  linarith

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Sampling.Setup P (width n)) (hh : ∀ z, 0 < h z) (m t d r : Nat → Nat)

local notation "M" => Sampling.Circle.seats m
local notation "Q" => queries m t d
local notation "XR" => (direct (plain P n m t d r))
local notation "XT" => (tagged (withTags P n m t d r))

local notation "μ" => Phase.Private.distribution S M Q h r

noncomputable def rawRate (z k : Nat) : ℝ :=
  (μ z).real {x | Game.Accept k true ((rawGame S hh M Q r z).run
      (rawActor XR Q z) k (fun _ ↦ true) x) ∧ Universal (hh z) (S.K z) (S.e z) x.2.1}

noncomputable def flexRate (z k : Nat) : ℝ :=
  (μ z).real {x | Game.Accept k true ((flexGame S hh M Q r z).run
      (flexActor XT z) k (fun _ ↦ true) x) ∧ Universal (hh z) (S.K z) (S.e z) x.2.1}

theorem raw_curve (live : S.Operational M Q h hh)
    (secure : Phase.Private.RawSecure hh S XR Q) : Curve t (rawRate S hh m t d r) := by
  apply curve
  apply operational_close S hh M Q r live
    (fun z k ↦ {x | Game.Accept k true ((rawGame S hh M Q r z).run
      (rawActor XR Q z) k (fun _ ↦ true) x)}) (target t)
  refine secure.1.mono fun z k _ ↦ ?_
  simp only [Phase.Private.rawKI,Game.ki,raw_ideal]
  exact le_rfl

theorem flex_curve (live : S.Operational M Q h hh)
    (secure : Phase.Private.FlexSecure hh S XT) : Curve t (flexRate S hh m t d r) := by
  apply curve
  apply operational_close S hh M Q r live
    (fun z k ↦ {x | Game.Accept k true ((flexGame S hh M Q r z).run
      (flexActor XT z) k (fun _ ↦ true) x)}) (target t)
  refine secure.1.mono fun z k _ ↦ ?_
  simp only [Phase.Private.flexKI,Game.ki,flex_ideal]
  exact le_rfl

end PrivateCircle

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
