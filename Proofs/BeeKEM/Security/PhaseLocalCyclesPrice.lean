module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

def price (q u : Nat) := Cycles.Meter.cost q + u + 12*q + 40

theorem price_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) :=
  (((Cycles.Meter.cost_poly pq).add pu).add ((PolyBound.const 12).mul pq)).add
    (PolyBound.const 40)

def LiveAt (rounds elapsed : Nat) : Cursor P n m → Prop
  | .done _ => True
  | .pending _ _ d trail h => d + trail.length = rounds ∧ h.length = elapsed+1

namespace Program

variable (A : Program P n m)

theorem loaded {i : Nat} {trail : List (User m)} {h : Observe P n m}
    (size : d + trail.length = A.rounds) (len : h.length = i+1)
    (rs : List (Request (User m))) : LiveAt A.rounds i (A.load trail h d rs).value := by
  cases rs with
  | cons => exact ⟨size,len⟩
  | nil =>
    cases d with
    | zero => trivial
    | succ d =>
      simp only [load,choose,LiveAt,List.length_cons,len,and_true]
      omega

theorem reached {i : Nat} {s : Cursor P n m} (hit : A.machine.Reached i s) :
    LiveAt A.rounds i s := by
  induction hit with
  | start y => exact A.loaded (trail := []) (h := [y]) (d := A.rounds) rfl rfl A.opening.value
  | @after i s r _ ask y ih =>
    cases s with
    | done => trivial
    | pending x xs d trail history =>
      obtain ⟨size,len⟩ := ih
      exact A.loaded (h := y :: history) size (congrArg Nat.succ len) xs

variable {A}

theorem Within.people (ok : A.Within q u) : A.xs.length ≤ q := by
  have size := ok.1
  unfold budget cost at size
  omega

theorem Within.rounds (ok : A.Within q u) : A.rounds ≤ q := by
  have size := ok.1
  unfold budget cost at size
  have le : A.rounds ≤ A.rounds * (A.wait+3) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem Within.wait (ok : A.Within q u) (pos : 0 < A.rounds) : A.wait ≤ q := by
  have size := ok.1
  unfold budget cost at size
  have le : A.wait + 3 ≤ A.rounds * (A.wait+3) := Nat.le_mul_of_pos_left _ pos
  omega

theorem Within.load (ok : A.Within q u) {trail : List (User m)} {h : Observe P n m}
    (size : d + trail.length = A.rounds) (len : h.length ≤ q+1)
    (rs : List (Request (User m))) :
    (A.load trail h d rs).steps ≤ u + 12*q + 30 := by
  obtain ⟨pick,last⟩ := ok.2 h len
  cases rs with
  | cons => simp only [Program.load]; omega
  | nil =>
    cases d with
    | zero => simp only [Program.load,choose]; omega
    | succ d =>
      have wait := ok.wait (by omega)
      have rounds := ok.rounds
      have users := ok.people
      simp only [Program.load,choose,counted_steps,queue_cost]
      omega

theorem Within.actor (ok : A.Within q u) : A.machine.Within q (price q u) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    have load := ok.load (trail := []) (h := [y]) (d := A.rounds) rfl
      (Nat.succ_le_succ (Nat.zero_le _)) A.opening.value
    have first : A.opening.steps ≤ Cycles.Meter.cost q := by
      apply A.opening_cost.trans
      unfold Cycles.Meter.cost Cycles.Meter.queueCost
      gcongr <;> exact ok.people
    change A.opening.steps + (A.load [] [y] A.rounds A.opening.value).steps + 4 ≤ _
    unfold price
    omega
  · intro i s _ _
    cases s <;> simp only [machine,move,price] <;> omega
  intro i s r hit lt _ y
  have live := A.reached hit
  cases s with
  | done => simp only [machine,resume,price]; omega
  | pending x xs d trail history =>
    obtain ⟨size,len⟩ := live
    have load := ok.load (h := y :: history) size (by simp only [List.length_cons]; omega) xs
    simp only [machine,resume,price]
    omega

end Program

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
