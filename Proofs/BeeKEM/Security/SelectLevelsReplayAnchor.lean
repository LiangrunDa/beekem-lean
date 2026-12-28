module

public import Proofs.BeeKEM.Security.SelectLevelsReplayTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

open Cost (collect collect_value collect_length collect_steps)
open Select.Meter (first first_value first_steps)
open Lottery.Audit (read read_value read_steps readBound read_poly)

variable (g : DAG) (qs : List (Query (User m)))

def anchor : Tick Nat :=
  let events := collect (fun a ↦ ⟨Roster.item a,4⟩) qs
  let start := Select.Meter.first (fun e ↦ ⟨decide (0 < e.1),2⟩) events.value
  ⟨(start.value.map Prod.fst).getD 0,events.steps + start.steps + 2⟩

theorem anchor_value :
    (anchor qs).value = (((Roster.events qs).find? fun z ↦ decide (0 < z.1)).map Prod.fst).getD 0 := by
  simp only [anchor,collect_value,first_value,Roster.events]

theorem anchor_steps (len : qs.length ≤ q+1) : (anchor qs).steps ≤ readBound (q+1) := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact collect_steps len fun _ _ ↦ le_rfl
  exact first_steps ((collect_length _ _).trans len) fun _ _ ↦ le_rfl

theorem anchor_le {v : BeeKEM.Sample (User m) P} (log : Roster.Aligned v g qs)
    (bound : Origin.Bounded q v) : (anchor qs).value ≤ q+1 := by
  rw [anchor_value]
  cases hit : (Roster.events qs).find? (fun z ↦ decide (0 < z.1)) with
  | none => exact Nat.zero_le _
  | some pair =>
    obtain ⟨j,evt⟩ := pair
    have found := List.find?_some hit
    have pos : 0 < j := of_decide_eq_true found
    have mem := ((log.records j pos evt).mp (List.mem_of_find?_eq_some hit)).1
    exact (bound j mem).2

def owner (op : Nat) : Tick (User m) :=
  let data := read qs (Roster.first g op)
  ⟨(data.value.map Roster.Event.author).getD 0,data.steps + 3*(op+1) + 5⟩

theorem owner_value : (owner g qs (anchor qs).value).value = HeaderLog.founder g qs := by
  simp only [owner,read_value,anchor_value,HeaderLog.founder,Roster.creator]

def ownerFee (q : Nat) := readBound (q+1) + 3*(q+2) + 5

theorem owner_steps (len : qs.length ≤ q+1) (small : (anchor qs).value ≤ q+1) :
    (owner g qs (anchor qs).value).steps ≤ ownerFee q :=
  Nat.add_le_add_right (Nat.add_le_add (read_steps qs _ len)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ small))) _

theorem owner_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ ownerFee (q z)) :=
  ((read_poly (pq.add (PolyBound.const 1))).add
    ((PolyBound.const 3).mul (pq.add (PolyBound.const 2)))).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
