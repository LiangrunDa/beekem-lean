module

public import Proofs.BeeKEM.Security.PhaseCostClosurePlan
public import Proofs.BeeKEM.Security.PhaseLearningJointPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Teach (Plan Plans)
open Teach.Meter (Code Codes Fast)

open Position (restrict)
open Wide.Select.Meter (Actor)
open Phase.Meter (Schedule readTicket ticket_steps readCost marked marked_steps marked_value
  marked_within setupCost read_poly setup_poly)
open Lottery.Audit.Honest (transcript record_eq record_log record_steps)

variable {P : Suite} {σ : Type} {n m q h N w p u b : Nat}
    {J : Partition (q+1) N} (R : Schedule J)
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Actor.Tagged P m n q σ) (X : Fin w → Tick (Draw P m q h))
    (k : Nat) (d : Seed n N (q+1)) (i : Seed n w (q+1))

def trial : Tick (Pair m) :=
  let index := readTicket n w (q+1) i
  let x := X index.value.1
  let B := Phase.Meter.marked R k d A
  let y := restrict (q+1) (cat index.value.2 (fun _ _ ↦ false))
  let ideal := transcript hh fill g pad B.value k x.value y (restrict (q+1) (fun _ ↦ false))
  let realRun := transcript hh fill g pad B.value k x.value y (restrict (q+1) (fun _ ↦ true))
  ⟨fun bit ↦ if bit then realRun.value else ideal.value,
    index.steps+x.steps+B.steps+ideal.steps+realRun.steps+10⟩

def Sized (q : Nat) (T : Pair m) : Prop :=
  ∀ bit, (T bit).log.length ≤ q+1 ∧ ViewBound (T bit).log (q+1)

theorem trial_log : Sized q (trial R hh fill g pad A X k d i).value := by
  intro bit
  cases bit
  · exact record_log hh fill g pad _ _ _ _ (restrict (q+1) (fun _ ↦ false))
  exact record_log hh fill g pad _ _ _ _ (restrict (q+1) (fun _ ↦ true))

theorem trial_value {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (valid : ∀ j, Valid K (X j).value) (room : Nat.clog 2 (q+2) < h)
    (go : Wide.Select.Matches g e f) :
    (trial R hh fill g pad A X k d i).value =
      Joint.run k (generate m q h hh K e) f
        (fun a ↦ Phase.stage J k d (Actor.select A a))
        (sample (Q := q+1) (fun j ↦ (X j).value) i) := by
  funext bit
  cases bit <;> simp only [trial,Phase.Meter.ticket_value,Bool.false_eq_true,↓reduceIte] <;>
    rw [record_eq _ _ _ _ _ _ (valid _) room go,marked_value] <;> rfl

def trialBound (n N m q h p u b : Nat) :=
  let one := Lottery.Audit.Honest.cost m q h (Phase.Meter.price (q+1) u 9)
  readCost n (q+1) + p + (setupCost n N (q+1) b+5) + one + one + 10

theorem trial_steps (cost : ∀ j, (X j).steps ≤ p) (actor : Actor.Fits A u)
    (load : R.Within b) :
    (trial R hh fill g pad A X k d i).steps ≤ trialBound n N m q h p u b := by
  have step := marked_within R k d A actor
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add _ (record_steps _ _ _ _ _ _ step _ _ _)
  apply Nat.add_le_add _ (record_steps _ _ _ _ _ _ step _ _ _)
  exact Nat.add_le_add (Nat.add_le_add (ticket_steps i) (cost _)) (marked_steps _ _ _ _ load)

theorem trial_poly {bits m q h N p u b : Nat → Nat} (pb : PolyBound bits) (pn : Short N)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound u) (pl : PolyBound b) :
    PolyBound (fun z ↦ trialBound (bits z) (N z) (m z) (q z) (h z) (p z) (u z) (b z)) :=
  let slots := pq.add (PolyBound.const 1)
  let stage := (setup_poly pb pn slots pl).add (PolyBound.const 5)
  let act := Phase.Meter.price_poly slots pu (PolyBound.const 9)
  let step := Lottery.Audit.Honest.cost_poly pm pq ph act
  (((((read_poly pb slots).add pp).add stage).add step).add step).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter
