module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateCircle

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

section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : Suite} {j a : Nat}

theorem ideal (D : Data (People j) Ω B (a+1)) (f : Transform Ω (a+1)) (k t d l : Nat) :
    ((uniform l).prod (law μ (uniform (a+1)))).real
      {x | Game.Accept k true (Sampling.Circle.play D f k t d (some (choice j x.1))
        (fun _ ↦ false) x.2)} = if 0 < k ∧ k ≤ t then 1/4 else 0 := by
  let E (p : People j × Bool) : Set (Coins Ω (Bits (a+1))) :=
    {ω | Game.Accept k true (Sampling.Circle.play D f k t d (some p) (fun _ ↦ false) ω)}
  let A : Phase.Private.DrawCode (fun _ ↦ l) (fun _ ↦ People j × Bool) :=
    fun _ i ↦ ⟨pick j i.val,10⟩
  have meas (p) : MeasurableSet (E p) := by
    let c := Sampling.Circle.rounds j d
    let W : Set (Bits (a+1) × Bits (a+1)) :=
      {v | (0 < k ∧ k ≤ t) ∧ ((v.1 0 == p.2) && v.2 0) = true}
    have eq : E p = (fun ω : Coins Ω (Bits (a+1)) ↦ (ω.2 (2*p.1.val),ω.2 c)) ⁻¹' W :=
      Set.ext fun ω ↦ Sampling.Circle.ideal D f k t d (some p) ω
    rw [eq]
    exact (Set.to_countable W).measurableSet.preimage
      (((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd))
  have same (p) : (law μ (uniform (a+1))).real (E p) =
      if 0 < k ∧ k ≤ t then 1/4 else 0 :=
    Sampling.Circle.curve μ D f k t d (some p)
  have val (u : Bits l) : (Phase.Private.read A 0 u).value = choice j u := by
    simp only [Phase.Private.read,A,encode_value,choice]
  refine Eq.trans ?_ ((Phase.Private.average (law μ (uniform (a+1))) A 0 E meas).trans ?_)
  · apply congrArg
    ext x
    change x.2 ∈ E (choice j x.1) ↔ x.2 ∈ E (Phase.Private.read A 0 x.1).value
    rw [val]
  · simp only [same]
    exact Lottery.Retry.mean_const (Phase.Private.positive _ _) _

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Sampling.Setup P (width n)) (hh : ∀ z, 0 < h z) (m t d r : Nat → Nat)

local notation "M" => Sampling.Circle.seats m
local notation "Q" => queries m t d
local notation "XR" => (direct (plain P n m t d r))
local notation "XT" => (tagged (withTags P n m t d r))

local notation "μ" => Phase.Private.distribution S M Q h r

theorem raw_ideal (z k : Nat) :
    (rawGame S hh M Q r z).outputProb (μ z) (rawActor XR Q z) k true (fun _ ↦ false) =
      if 0 < k ∧ k ≤ t z then 1/4 else 0 := by
  simp only [Game.outputProb,raw_eq]
  exact ideal _ _ _ _ _ _ _

theorem flex_ideal (z k : Nat) :
    (flexGame S hh M Q r z).outputProb (μ z) (flexActor XT z) k true (fun _ ↦ false) =
      if 0 < k ∧ k ≤ t z then 1/4 else 0 := by
  simp only [Game.outputProb,flex_eq]
  exact ideal _ _ _ _ _ _ _

end PrivateCircle

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
