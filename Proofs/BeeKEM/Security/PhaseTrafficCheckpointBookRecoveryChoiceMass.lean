module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoiceProbability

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

namespace Recovery

namespace Choice

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open Private (rawGame flexGame distribution rawActor flexActor protocol)
open MeasureTheory
open Sampling (Setup)

def exposed (t : Trace 2) := Query.compromise 0 Rejoin.before ∈ t.log

set_option maxRecDepth 7000 in
theorem exposed_sample (again : Bool) : exposed (sample again) ↔ again = true := by
  rw [exposed,← Scan.mem_leaks]
  cases again <;> decide +kernel

private theorem transfer {t v : Trace 2} {b : Bool}
    (eq : Public.visible t = {v with guess := t.guess}) (same : exposed v ↔ b = true) :
    exposed t ↔ b = true := by
  have h : exposed (Public.visible t) ↔ b = true := by
    rw [eq]
    exact same
  exact h

theorem response {P : Suite} {n : Nat} {Ω : Type} (flip : Bool) (vote : Vote)
    (D : Data (User 2) Ω P (n+1)) (f : Transform Ω (n+1))
    (x : Ω) (y : Nat → Bits (n+1)) (k : Nat) (w : Nat → Bool) :
    exposed ((D.derived f).game.run ((Machine.code (code flip vote P n)).player 53) k w (x,y)) ↔
      (flip != signal D f x k) = true := by
  obtain ⟨_,eq,_⟩ := actual flip vote D f x y k w
  exact transfer (v := sample (flip != signal D f x k)) eq (exposed_sample _)

def branchOnly : Vote := fun a _ _ _ ↦ a

theorem half : baseline branchOnly = 1/2 := by
  simp [baseline,chance,result,branchOnly,IdealSecret.Bits]
  norm_num

variable (vote : Vote) {P : Nat → Suite} {h l : Nat → Nat}
    (S : Setup P (widths l)) (hh : ∀ z, 0 < h z) (z k : Nat) (w : Nat → Bool)

local notation "tape" => Private.Sample P (widths l) users queries h tosses z
local notation "coins" => Draw (P z) 2 52 (h z)

def restoreRaw (b : Bool) (x : coins) : Bool :=
  b != signal (protocol S hh users queries z) Data.unchanged x k

def restoreFlex (b : Bool) (x : coins) : Bool :=
  (b != decide (Derived.tags x 0 = Derived.tags x 1)) !=
    signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x k

theorem raw_exposed (ω : tape) :
    exposed ((rawGame S hh users queries tosses z).run
      (rawActor (plain vote P l) queries z) k w ω) ↔
    ω ∈ Private.event mode z (score (l z) branchOnly (restoreRaw S hh z k)) := by
  simp only [rawGame,rawActor,Private.run]
  rw [← Data.original_run]
  let b := (Private.read mode z ω.1).value
  exact response b vote (protocol S hh users queries z) Data.unchanged ω.2.1 ω.2.2 k w

theorem flex_exposed (ω : tape) :
    exposed ((flexGame S hh users queries tosses z).run
      (flexActor (derived vote P l) z) k w ω) ↔
    ω ∈ Private.event mode z (score (l z) branchOnly (restoreFlex S hh z k)) := by
  simp only [flexGame,flexActor,Private.run,Source.compiled_run]
  let b := (Private.read mode z ω.1).value
  let tags := Derived.tags ω.2.1
  exact response (b != decide (tags 0 = tags 1)) vote (protocol S hh users queries z)
    (Derived.transform (S.enc z) (S.decode z)) ω.2.1 ω.2.2 k w
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_half :
    (distribution S users queries h tosses z).real
      {ω | exposed ((rawGame S hh users queries tosses z).run
        (rawActor (plain vote P l) queries z) k w ω)} = 1/2 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (raw_exposed vote S hh z k w))) ?_
  apply Eq.trans _ half
  apply probability _ _ _ _ _ (fun _ ↦ measurable_of_countable _)
  intro x
  unfold restoreRaw
  cases signal (protocol S hh users queries z) Data.unchanged x k <;> decide

theorem flex_half :
    (distribution S users queries h tosses z).real
      {ω | exposed ((flexGame S hh users queries tosses z).run
        (flexActor (derived vote P l) z) k w ω)} = 1/2 := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  refine Eq.trans (congrArg (distribution S users queries h tosses z).real
    (Set.ext (flex_exposed vote S hh z k w))) ?_
  apply Eq.trans _ half
  apply probability _ _ _ _ _ (fun _ ↦ measurable_of_countable _)
  intro x
  unfold restoreFlex
  cases decide (Derived.tags x 0 = Derived.tags x 1) <;>
    cases signal (protocol S hh users queries z) (Derived.transform (S.enc z) (S.decode z)) x k <;>
      decide

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
