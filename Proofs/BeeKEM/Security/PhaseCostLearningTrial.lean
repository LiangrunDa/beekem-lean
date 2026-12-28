module

public import Proofs.BeeKEM.Security.PhaseCostLearningRecords
public import Proofs.BeeKEM.Security.PhaseLearningSample
public import Proofs.BeeKEM.Security.LotteryCostHonest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open Position (restrict)
open Wide.Select.Meter (Actor)
open Phase.Meter (Schedule readTicket ticket_steps readCost marked marked_steps marked_value
  marked_within setupCost read_poly setup_poly)

variable {P : Suite} {σ : Type} {n m q h N w p u b : Nat}
    {J : Partition (q+1) N} (R : Schedule J)
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Actor.Tagged P m n q σ) (X : Fin w → Tick (Draw P m q h))
    (k : Nat) (d : Seed n N (q+1)) (i : Seed n w (q+1))

def trial : Tick (Transcript (User m)) :=
  let index := readTicket n w (q+1) i
  let x := X index.value.1
  let B := Phase.Meter.marked R k d A
  let y := cat index.value.2 (fun _ _ ↦ false)
  let t := Lottery.Audit.Honest.transcript hh fill g pad B.value k x.value
    (restrict (q+1) y) (restrict (q+1) (fun _ ↦ false))
  ⟨t.value,index.steps+x.steps+B.steps+t.steps+7⟩

theorem trial_log :
    let t := (trial R hh fill g pad A X k d i).value
    t.log.length ≤ q+1 ∧ ViewBound t.log (q+1) :=
  Lottery.Audit.Honest.record_log hh fill g pad _ _ _ _ _

theorem trial_value {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (valid : ∀ j, Valid K (X j).value) (room : Nat.clog 2 (q+2) < h) (go : Wide.Select.Matches g e f) :
    (trial R hh fill g pad A X k d i).value =
      Pack.Block.ideal k (generate m q h hh K e) f
        (fun a ↦ Phase.stage J k d (Actor.select A a))
        (sample (Q := q+1) (fun j ↦ (X j).value) i) := by
  simp only [trial,Phase.Meter.ticket_value]
  rw [Lottery.Audit.Honest.record_eq _ _ _ _ _ _ (valid _) room go,marked_value]
  rfl

def trialBound (n N m q h p u b : Nat) :=
  readCost n (q+1) + p + (setupCost n N (q+1) b+5) +
    Lottery.Audit.Honest.cost m q h (Phase.Meter.price (q+1) u 9) + 7

theorem trial_steps (cost : ∀ j, (X j).steps ≤ p) (actor : Actor.Fits A u)
    (load : R.Within b) :
    (trial R hh fill g pad A X k d i).steps ≤ trialBound n N m q h p u b := by
  apply Nat.add_le_add_right _ 7
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (ticket_steps i) (cost _)) (marked_steps _ _ _ _ load)
  · exact Lottery.Audit.Honest.record_steps _ _ _ _ _ _ (marked_within _ _ _ _ actor) _ _ _

theorem trial_poly {bits m q h N p u b : Nat → Nat} (pb : PolyBound bits) (pn : Short N)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound u) (pl : PolyBound b) :
    PolyBound (fun z ↦ trialBound (bits z) (N z) (m z) (q z) (h z) (p z) (u z) (b z)) :=
  let slots := pq.add (PolyBound.const 1)
  let stage := (setup_poly pb pn slots pl).add (PolyBound.const 5)
  let act := Phase.Meter.price_poly slots pu (PolyBound.const 9)
  let step := Lottery.Audit.Honest.cost_poly pm pq ph act
  ((((read_poly pb slots).add pp).add stage).add step).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
