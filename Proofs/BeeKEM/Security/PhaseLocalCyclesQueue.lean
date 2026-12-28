module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesAdaptive
public import Proofs.BeeKEM.Security.PhaseCostCyclesStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

structure Program (P : Suite) (n m : Nat) where
  first : User m
  second : User m
  xs : List (User m)
  good : (first :: second :: xs).Nodup
  wait : Nat
  rounds : Nat
  select : Observe P n m → Tick {x // x ∈ first :: second :: xs}
  finish : Observe P n m → Tick Bool

namespace Program

variable (A : Program P n m)

def pick : Choose P n m (A.first :: A.second :: A.xs) :=
  fun log ↦ (A.select log.reverse).value

def judge : Round.Judge (User m) P n := fun log ↦ (A.finish log.reverse).value

def player := adaptive A.first A.second A.xs A.wait A.rounds A.pick A.judge

def budget := cost A.xs.length A.wait A.rounds

theorem bound : Game.QueryBound A.player A.budget :=
  queries A.good A.wait A.rounds A.pick A.judge

theorem approved : Renew.BranchRule.Allowed (policy m (base A.xs)) A.player :=
  LocalCycles.approved A.good A.wait A.rounds A.pick A.judge

def Within (q u : Nat) : Prop :=
  A.budget ≤ q ∧
  ∀ log : Observe P n m, log.length ≤ q+1 →
    (A.select log).steps ≤ u ∧ (A.finish log).steps ≤ u

def opening : Tick (List (Request (User m))) :=
  let l := A.xs.length
  let sent := Cycles.Meter.distribute A.first (l+5) (A.second :: A.xs) []
  let prefixRun := Cycles.Meter.collect A.first A.second A.xs
    (request A.first (l+5) ++ sent.value)
  ⟨prefixRun.value,prefixRun.steps+sent.steps+2*l+15⟩

theorem opening_value : A.opening.value = start A.first A.second A.xs := by
  simp only [opening,Cycles.Meter.collect_value,Cycles.Meter.distribute_value,List.append_nil,
    start,List.append_assoc,base]

theorem opening_cost : A.opening.steps ≤ Cycles.Meter.cost A.xs.length := by
  simp only [opening,Cycles.Meter.distribute_steps,List.length_cons]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Cycles.Meter.collect_steps _ _ _ _) _) _) _) ?_
  unfold Cycles.Meter.cost
  omega

def counted (x : User m) : List (User m) → Tick Nat
  | [] => ⟨counters A.first (base A.xs) x, 2*A.xs.length+6⟩
  | y :: trail =>
    let old := counted x trail
    ⟨if x = y then old.value + A.wait + 1 else old.value,old.steps + 6⟩

def issued : List (User m) → (User m → Nat)
  | [] => counters A.first (base A.xs)
  | y :: trail => raise (issued trail) y A.wait

theorem counted_value (x : User m) (trail : List (User m)) :
    (A.counted x trail).value = A.issued trail x := by
  induction trail with
  | nil => rfl
  | cons y ys ih =>
    rw [counted,issued,raise]
    dsimp only
    split
    · subst y; rw [ih]
    exact ih

theorem counted_steps (x : User m) (trail : List (User m)) :
    (A.counted x trail).steps = 2*A.xs.length+6 + 6*trail.length := by
  induction trail with
  | nil => simp [counted]
  | cons y ys ih =>
    simp only [counted,List.length_cons,ih]
    omega

end Program

def queue (x : User m) (c : Nat) : Nat → Tick (Request (User m) × List (Request (User m)))
  | 0 => ⟨(.compromise x,request x c),6⟩
  | r+1 =>
    let tail := queue x c r
    ⟨(.update x,tail.value.1 :: tail.value.2),tail.steps+4⟩

theorem queue_value (x : User m) (c r : Nat) :
    (queue x c r).value.1 :: (queue x c r).value.2 =
      steps x r ++ [.compromise x] ++ request x c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [queue,ih,steps,List.replicate_succ,List.cons_append]

theorem queue_cost (x : User m) (c r : Nat) : (queue x c r).steps = 4*r+6 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [queue,ih]
    omega

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
