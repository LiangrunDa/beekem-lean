module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterCrossRun
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoiceLaw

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Cross

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open Recovery
open Private (rawGame flexGame distribution rawActor flexActor protocol)
open MeasureTheory
open Sampling (Setup)

def rows (v : Vote) :=
  Finset.univ.filter (fun p : Bool × Bool × Bool ↦ v p.1 p.2.1 p.2.2)

def lift (v : Vote) : Choice.Vote := fun a b c _ ↦ v a b c

theorem lift_count (v : Vote) : Choice.tableCount (lift v) = (rows v).card * 2 := by
  have h : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [← h,← Finset.card_product,Choice.tableCount]
  refine Finset.card_bij
    (fun p _ ↦ ((p.1,p.2 0,p.2 1),p.2 2)) ?_ ?_ ?_
  · intro p hp
    simpa [rows,Choice.result,lift] using (Finset.mem_filter.mp hp).2
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
    simp only [Prod.mk.injEq] at eq
    refine Prod.ext eq.1.1 ?_
    change b = d
    funext i
    fin_cases i
    · exact eq.1.2.1
    · exact eq.1.2.2
    exact eq.2
  rintro ⟨⟨a,b,c⟩,d⟩ h
  refine ⟨(a,![b,c,d]),?_,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simpa [Choice.result,lift,rows] using h

noncomputable def baseline (v : Vote) := (rows v).card / (8 : ℝ)

theorem lift_baseline (v : Vote) : Choice.baseline (lift v) = baseline v := by
  rw [Choice.baseline_count,lift_count,baseline,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable (vote : Vote) {P : Nat → Suite} {h l : Nat → Nat}
    (S : Setup P (widths l)) (hh : ∀ z, 0 < h z) (z : Nat)

local notation "tape" => Private.Sample P (widths l) users queries h tosses z
local notation "coins" => Draw (P z) 1 29 (h z)

def rawTurn (b : Bool) (x : coins) : Bool :=
  b != signal (protocol S hh users queries z) Data.unchanged x 1

def flexTurn (b : Bool) (x : coins) : Bool :=
  (b != decide (Derived.tags x 0 = Derived.tags x 1)) !=
    signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x 1

theorem raw_opposite (x : coins) : rawTurn S hh z false x ≠ rawTurn S hh z true x := by
  unfold rawTurn
  cases signal (protocol S hh users queries z) Data.unchanged x 1 <;> decide

theorem flex_opposite (x : coins) : flexTurn S hh z false x ≠ flexTurn S hh z true x := by
  unfold flexTurn
  cases decide (Derived.tags x 0 = Derived.tags x 1) <;>
    cases signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x 1 <;>
      decide

theorem raw_iff (ω : tape) :
    Game.Accept 1 true ((rawGame S hh users queries tosses z).run
      (rawActor (plain vote P l) queries z) 1 (fun _ ↦ false) ω) ↔
    ω ∈ Private.event Choice.mode z (Choice.score (l z) (lift vote) (rawTurn S hh z)) := by
  simp only [rawGame,rawActor,Private.run]
  rw [← Data.original_run]
  let b := (Private.read Choice.mode z ω.1).value
  exact ideal_accept b vote (protocol S hh users queries z) Data.unchanged ω.2.1 ω.2.2

theorem flex_iff (ω : tape) :
    Game.Accept 1 true ((flexGame S hh users queries tosses z).run
      (flexActor (derived vote P l) z) 1 (fun _ ↦ false) ω) ↔
    ω ∈ Private.event Choice.mode z (Choice.score (l z) (lift vote) (flexTurn S hh z)) := by
  simp only [flexGame,flexActor,Private.run,Source.compiled_run]
  let b := (Private.read Choice.mode z ω.1).value
  let tags := Derived.tags ω.2.1
  exact ideal_accept (b != decide (tags 0 = tags 1)) vote (protocol S hh users queries z)
    (Derived.transform (S.enc z) (S.decode z)) ω.2.1 ω.2.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_probability :
    (rawGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
      (rawActor (plain vote P l) queries z) 1 true (fun _ ↦ false) = baseline vote := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (raw_iff vote S hh z))) ?_
  rw [← lift_baseline]
  exact Choice.probability (draws (S.S z) 1 29 (h z)) (l z) (lift vote) _ z
    (fun _ ↦ measurable_of_countable _) (raw_opposite S hh z)

theorem flex_probability :
    (flexGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
      (flexActor (derived vote P l) z) 1 true (fun _ ↦ false) = baseline vote := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (flex_iff vote S hh z))) ?_
  rw [← lift_baseline]
  exact Choice.probability (draws (S.S z) 1 29 (h z)) (l z) (lift vote) _ z
    (fun _ ↦ measurable_of_countable _) (flex_opposite S hh z)

theorem raw_curve (secure : Private.RawSecure hh S (plain vote P l) queries) :
    Negligible (fun z ↦ ENNReal.ofReal
      |(rawGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
        (rawActor (plain vote P l) queries z) 1 true (fun _ ↦ true) - baseline vote|) := by
  have h := secure.1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  simp only [Private.rawKI,Game.ki,raw_probability] at h
  exact h

theorem flex_curve (secure : Private.FlexSecure hh S (derived vote P l)) :
    Negligible (fun z ↦ ENNReal.ofReal
      |(flexGame S hh users queries tosses z).outputProb (distribution S users queries h tosses z)
        (flexActor (derived vote P l) z) 1 true (fun _ ↦ true) - baseline vote|) := by
  have h := secure.1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  simp only [Private.flexKI,Game.ki,flex_probability] at h
  exact h

end Cross

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
