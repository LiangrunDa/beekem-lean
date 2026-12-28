module

public import Proofs.BeeKEM.Security.PhaseRepeatedCurve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def intervals : Nat → List (Query U) → List Nat
  | _, [] => []
  | i, .challenge _ _ op :: qs => (op-i) :: intervals (op+1) qs
  | i, _ :: qs => intervals i qs

theorem intervals_turns (a : U) (d count j : Nat) (qs : List (Query U)) :
    intervals j (turns a d count ++ qs) = intervals j qs := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => simp only [turns,List.cons_append,intervals,ih]

theorem intervals_timeline (a : U) (d : Nat) (s : View) (rs : List Nat) :
    intervals d (timeline a d s rs) = rs := by
  induction rs generalizing d s with
  | nil => rfl
  | cons r rs ih =>
    simp only [timeline,blockLog,List.append_assoc,intervals_turns,receipt,List.cons_append,
      List.nil_append,intervals,Nat.add_sub_cancel_left,ih]

theorem history_injective {s t : View} {rs ls : List Nat}
    (eq : history a b xs s rs = history a b xs t ls) : rs = ls := by
  have h := congrArg (intervals (xs.length+6)) (List.append_cancel_left eq)
  simpa only [intervals_timeline] using h

def schedule (r d : Nat) (v : Nat → Bool) : List Nat :=
  List.ofFn fun i : Fin d ↦ if v i.val then r+1 else r

theorem schedule_iff (r d : Nat) (v u : Nat → Bool) :
    schedule r d v = schedule r d u ↔ ∀ j < d, v j = u j := by
  simp only [schedule,List.ofFn_injective.eq_iff,funext_iff,Fin.forall_iff]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  cases v j <;> cases u j <;> simp

def policy (t : Nat → Bits (n+1)) (j : Nat) (v : Bool) : Nat → Bool
  | 0 => v
  | i+1 => t (j+i) 0

theorem read_schedule (t : Nat → Bits (n+1)) (r d j : Nat) (v : Bool) :
    (read (chain r d v) j t).1 = schedule r d (policy t j v) := by
  induction d generalizing j v with
  | zero => simp [chain,read,schedule]
  | succ d ih =>
    rw [chain,read]
    change (if v then r+1 else r) :: (read _ (j+1) t).1 = _
    rw [ih, schedule, schedule, List.ofFn_succ]
    refine congrArg ((if v then r+1 else r) :: ·) (congrArg List.ofFn ?_)
    funext i
    simp only [Fin.val_succ]
    have h : policy t (j+1) (t j 0) i.val = policy t j v (i.val+1) := by
      cases i.val with
      | zero => rfl
      | succ l => rw [policy,policy, show j+1+l=j+(l+1) by omega]
    rw [h]

theorem ideal_schedule (t : Nat → Bits (n+1)) (r d : Nat) :
    (ideal (chain r d) t).1 = schedule r d (signal t) := by
  rw [ideal,read_schedule]
  rfl

theorem ideal_guess (t : Nat → Bits (n+1)) (r d : Nat) :
    (ideal (chain r d) t).2 = signal t d := by
  cases d with
  | zero => rfl
  | succ d => exact last_bit t _ _ _

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
