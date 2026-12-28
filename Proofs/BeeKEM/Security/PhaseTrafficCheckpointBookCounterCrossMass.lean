module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterCrossProbability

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

def pathEvent (want : Bool) (t : Trace 1) : Prop :=
  Scan.leaks t.log = snapshots want ∧
  label (field plan) t 6 = (if want then 0 else 1) ∧
  Scan.points t.log = {10,11} ∧ t.dag.past 10 = Finset.Icc 1 9 ∧ t.dag.past 11 = Finset.Icc 1 9

theorem path_sample (want more : Bool) : pathEvent want (sample more) ↔ (more == want) = true := by
  obtain ⟨leaks,_,points,past⟩ := history more
  constructor
  · intro h
    have bit := (selected more).2.2.symm.trans h.2.1
    cases want <;> cases more <;> first | rfl | contradiction
  intro eq
  obtain rfl := beq_iff_eq.mp eq
  exact ⟨leaks,(selected more).2.2,points,past⟩

private theorem transfer {t v : Trace 1} {b want : Bool}
    (eq : Public.visible t = {v with guess := t.guess})
    (same : pathEvent want v ↔ (b == want) = true) :
    pathEvent want t ↔ (b == want) = true := by
  have h : pathEvent want (Public.visible t) ↔ (b == want) = true := by
    rw [eq]
    exact same
  exact h

theorem response {P : Suite} {n : Nat} {Ω : Type} (want flip : Bool) (vote : Vote)
    (D : Data (User 1) Ω P (n+1)) (f : Transform Ω (n+1))
    (x : Ω) (y : Nat → Bits (n+1)) (k : Nat) (w : Nat → Bool) :
    pathEvent want ((D.derived f).game.run ((Machine.code (code flip vote P n)).player 30) k w (x,y)) ↔
      ((flip != signal D f x k) == want) = true := by
  obtain ⟨_,eq,_⟩ := actual flip vote D f x y k w
  exact transfer (v := sample (flip != signal D f x k)) eq (path_sample _ _)

def branchOnly (want : Bool) : Choice.Vote := fun a _ _ _ ↦ a == want

theorem half (want : Bool) : Choice.baseline (branchOnly want) = 1/2 := by
  cases want <;> simp [Choice.baseline,Choice.chance,Choice.result,branchOnly,IdealSecret.Bits] <;>
    norm_num

variable (vote : Vote) {P : Nat → Suite} {h l : Nat → Nat}
    (S : Setup P (widths l)) (hh : ∀ z, 0 < h z) (z k : Nat) (w : Nat → Bool) (want : Bool)

local notation "tape" => Private.Sample P (widths l) users queries h tosses z
local notation "coins" => Draw (P z) 1 29 (h z)

def restoreRaw (b : Bool) (x : coins) : Bool :=
  b != signal (protocol S hh users queries z) Data.unchanged x k

def restoreFlex (b : Bool) (x : coins) : Bool :=
  (b != decide (Derived.tags x 0 = Derived.tags x 1)) !=
    signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x k

theorem raw_path (ω : tape) :
    pathEvent want ((rawGame S hh users queries tosses z).run
      (rawActor (plain vote P l) queries z) k w ω) ↔
    ω ∈ Private.event Choice.mode z (Choice.score (l z) (branchOnly want) (restoreRaw S hh z k)) := by
  simp only [rawGame,rawActor,Private.run]
  rw [← Data.original_run]
  let b := (Private.read Choice.mode z ω.1).value
  exact response want b vote (protocol S hh users queries z) Data.unchanged ω.2.1 ω.2.2 k w

theorem flex_path (ω : tape) :
    pathEvent want ((flexGame S hh users queries tosses z).run
      (flexActor (derived vote P l) z) k w ω) ↔
    ω ∈ Private.event Choice.mode z (Choice.score (l z) (branchOnly want) (restoreFlex S hh z k)) := by
  simp only [flexGame,flexActor,Private.run,Source.compiled_run]
  let b := (Private.read Choice.mode z ω.1).value
  let tags := Derived.tags ω.2.1
  exact response want (b != decide (tags 0 = tags 1)) vote (protocol S hh users queries z)
    (Derived.transform (S.enc z) (S.decode z)) ω.2.1 ω.2.2 k w
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_half :
    (distribution S users queries h tosses z).real
      {ω | pathEvent want ((rawGame S hh users queries tosses z).run
        (rawActor (plain vote P l) queries z) k w ω)} = 1/2 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (raw_path vote S hh z k w want))) ?_
  apply Eq.trans _ (half want)
  apply Choice.probability _ _ _ _ _ (fun _ ↦ measurable_of_countable _)
  intro x
  unfold restoreRaw
  cases signal (protocol S hh users queries z) Data.unchanged x k <;> decide

theorem flex_half :
    (distribution S users queries h tosses z).real
      {ω | pathEvent want ((flexGame S hh users queries tosses z).run
        (flexActor (derived vote P l) z) k w ω)} = 1/2 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (flex_path vote S hh z k w want))) ?_
  apply Eq.trans _ (half want)
  apply Choice.probability _ _ _ _ _ (fun _ ↦ measurable_of_countable _)
  intro x
  unfold restoreFlex
  cases decide (Derived.tags x 0 = Derived.tags x 1) <;>
    cases signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x k <;>
      decide

end Cross

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
