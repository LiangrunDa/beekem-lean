module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchLaw
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

open Private (rawGame flexGame distribution rawActor flexActor protocol)
open MeasureTheory
open Sampling (Setup)
open Lottery.Retry (mean)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : Nat} (vote : Bool → Ballot)

def mode : Private.DrawCode tosses (fun _ ↦ Bool) :=
  fun _ i ↦ ⟨coin i.val,1⟩

def outcome (n : Nat) (spill : Bool) : Set (Coins Ω (Bits (n+1))) :=
  {ω | vote spill (ω.2 0 0) (ω.2 1 0) = true}

theorem measurable_outcome (n : Nat) (spill : Bool) :
    MeasurableSet (outcome (Ω := Ω) vote n spill) := by
  have one (j : Nat) : Measurable (fun ω : Coins Ω (Bits (n+1)) ↦ ω.2 j 0) :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply j).comp measurable_snd)
  exact (measurableSet_singleton true).preimage
    ((measurable_of_finite (fun p : Bool × Bool ↦ vote spill p.1 p.2)).comp
      ((one 0).prodMk (one 1)))

noncomputable def baseline : ℝ := (chance (vote false) + chance (vote true)) / 2

theorem law_outcome (n z : Nat) :
    ((uniform (tosses z)).prod (law μ (uniform (n+1)))).real
      (Private.event mode z (outcome vote n)) = baseline vote := by
  rw [Private.average _ _ _ _ (measurable_outcome _ _)]
  have cell (spill : Bool) : (law μ (uniform (n+1))).real (outcome vote n spill) =
      chance (vote spill) := by
    simpa only [outcome,Set.mem_univ,true_and,probReal_univ,one_mul] using
      vote_probability μ n MeasurableSet.univ (vote spill)
  simp_rw [cell]
  change mean (fun i : Fin 2 ↦ chance (vote (Private.fix mode i.val z))) = _
  rw [mean,Fin.sum_univ_two]
  change (chance (vote false) + chance (vote true)) / (↑(2 : Nat) : ℝ) = _
  rw [Nat.cast_ofNat]
  rfl

theorem half_baseline : baseline (fun _ ↦ Bool.xor) = 1/2 := by
  rw [baseline,chance_xor]
  norm_num

variable {P : Nat → Suite} {h l : Nat → Nat}
    (S : Setup P (widths l)) (hh : ∀ z, 0 < h z) (z : Nat)

local notation "tape" => Private.Sample P (widths l) users queries h tosses z

theorem raw_iff (ω : tape) :
    Game.Accept 1 true ((rawGame S hh users queries tosses z).run
      (rawActor (plain P l vote) queries z) 1 (fun _ ↦ false) ω) ↔
    ω ∈ Private.event mode z (outcome vote (l z)) := by
  simp only [rawGame,rawActor,Private.run]
  rw [← Data.original_run]
  let b := (Private.read mode z ω.1).value
  exact ideal_accept b true (vote b) (protocol S hh users queries z) Data.unchanged ω.2.1 ω.2.2

theorem flex_iff (ω : tape) :
    Game.Accept 1 true ((flexGame S hh users queries tosses z).run
      (flexActor (derived P l vote) z) 1 (fun _ ↦ false) ω) ↔
    ω ∈ Private.event mode z (outcome vote (l z)) := by
  simp only [flexGame,flexActor,Private.run,Source.compiled_run]
  let b := (Private.read mode z ω.1).value
  let tags := Derived.tags ω.2.1
  exact ideal_accept b (decide (tags 0 = tags 1)) (vote b) (protocol S hh users queries z)
    (Derived.transform (S.enc z) (S.decode z)) ω.2.1 ω.2.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem raw_probability :
    (rawGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
      (rawActor (plain P l vote) queries z) 1 true (fun _ ↦ false) = baseline vote := by
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (raw_iff vote S hh z))) ?_
  exact law_outcome (draws (S.S z) 2 30 (h z)) vote (l z) z

theorem flex_probability :
    (flexGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
      (flexActor (derived P l vote) z) 1 true (fun _ ↦ false) = baseline vote := by
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (flex_iff vote S hh z))) ?_
  exact law_outcome (draws (S.S z) 2 30 (h z)) vote (l z) z

theorem raw_curve (secure : Private.RawSecure hh S (plain P l vote) queries) :
    Negligible (fun z ↦ ENNReal.ofReal
      |(rawGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
        (rawActor (plain P l vote) queries z) 1 true (fun _ ↦ true) - baseline vote|) := by
  have h := secure.1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  simp only [Private.rawKI,Game.ki,raw_probability] at h
  exact h

theorem flex_curve (secure : Private.FlexSecure hh S (derived P l vote)) :
    Negligible (fun z ↦ ENNReal.ofReal
      |(flexGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
        (flexActor (derived P l vote) z) 1 true (fun _ ↦ true) - baseline vote|) := by
  have h := secure.1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  simp only [Private.flexKI,Game.ki,flex_probability] at h
  exact h

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
