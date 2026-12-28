module

public import Proofs.BeeKEM.Security.PastLogCatalogue
public import Proofs.BeeKEM.Security.GeneralSelectSpan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.PastLog

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

open Timing

variable (q k : Nat) (t : Transcript (User m))

def Short (i : Slot q) (x : User m) (s : View) : Prop :=
  let cuts := boundaries t.dag t.log i x s
  cuts.Nonempty ∧ Scan.later t.log s x (cuts.sup id) < k

def Uncovered : Prop :=
  ∃ i : Slot q, Screen.Accept k i.val t ∧
    ∃ x s, Query.compromise x s ∈ t.log ∧ Short q k t i x s

theorem short_iff (i : Slot q) :
    (∃ x s, Query.compromise x s ∈ t.log ∧ Short q k t i x s) ↔
      ¬ Cleared t.dag t.log k i := by
  rw [← clears_iff]
  simp only [Short, clears, List.all_eq_true, Prod.forall, Scan.mem_leaks,
    decide_eq_true_eq]
  push Not
  rfl

theorem uncovered_iff (log : Actual t.dag t.log) :
    Uncovered q k t ↔ Residual.outside (Residual.timely q k) k t := by
  rw [Uncovered, Residual.outside_timely]
  apply exists_congr
  intro i
  refine and_congr_right fun score ↦ ?_
  rw [short_iff, cleared_iff_timed log score.1.1 ⟨score.2.1, Nat.succ_pos _, score.2.2⟩,
    ← least_timed_iff]

variable {Ω : Type} (D : Data (User m) Ω P n)
    (f : Transform Ω n) (B : Ω → Player P n m)

def event (b : Bool) : Set (Coins Ω (Bits n)) :=
  {w | Uncovered q k (Public.visible ((D.derived f).game.run (B w.1) k (fun _ ↦ b) w))}

theorem event_eq (b : Bool) :
    event q k D f B b = Residual.event (Residual.timely q k) D f B k b := by
  ext w
  exact uncovered_iff q k _ (actual_derived D k w (fun _ ↦ b) (B w.1) f)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable (b : Bool) : MeasurableSet (event q k D f B b) := by
  rw [event_eq]
  exact Residual.measurable ..

noncomputable def rate (μ : Measure Ω) (b : Bool) : ℝ :=
  (law μ (uniform n)).real (event q k D f B b)

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem rate_eq (μ : Measure Ω) :
    rate q k D f B μ = Residual.rate (Residual.timely q k) D f B k μ := by
  funext b
  rw [rate, event_eq]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.PastLog
