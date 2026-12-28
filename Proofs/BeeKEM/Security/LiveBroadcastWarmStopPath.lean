module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n p q r h u k : Nat}

variable (test : Test P) (width : Fin (m+1)) (r p : Nat) (read : Reports P)

def full (m p r : Nat) : Outcome (0 : All.People m) :=
  ⟨p,group (Fin.last m) (r+1)⟩

def quick (width : Fin (m+1)) (i r : Nat) : Outcome (0 : All.People m) :=
  ⟨i,group width r⟩

theorem full_iff :
    result test width r read 0 p = full m p r ↔ clear test read 0 p := by
  constructor
  · intro done
    by_contra notAll
    obtain ⟨j,lo,hi,_,_,eq⟩ := earlier test width r read 0 p notAll
    have late : j-1 = p := congrArg Outcome.early (eq.symm.trans done)
    omega
  · intro same
    simpa only [Nat.zero_add, full] using complete test width r read 0 p same

theorem quick_iff {i : Nat} (lt : i < p) :
    result test width r read 0 p = quick width i r ↔
      clear test read 0 i ∧ ¬ clear test read 0 (i+1) := by
  by_cases stopped : clear test read 0 p
  · rw [(full_iff test width r p read).mpr stopped]
    have early : clear test read 0 (i+1) :=
      fun j lo hi ↦ stopped j lo (by omega)
    have ne : full m p r ≠ quick width i r := fun eq ↦
      Nat.ne_of_gt lt (congrArg Outcome.early eq)
    simp only [ne, early, not_true_eq_false, and_false]
  obtain ⟨j,lo,hi,old,now,eq⟩ := earlier test width r read 0 p stopped
  rw [eq]
  constructor
  · intro selected
    have current : j-1 = i := congrArg Outcome.early selected
    refine ⟨fun s hs le ↦ old s hs (by omega), fun missed ↦ ?_⟩
    exact (Ne.symm Bool.false_ne_true) (now.symm.trans (missed j lo (by omega)))
  · rintro ⟨before,latest⟩
    have high : j ≤ i+1 := by
      by_contra! huge
      exact latest (fun s hs le ↦ old s hs (by omega))
    have low : i < j := by
      by_contra! small
      exact (Ne.symm Bool.false_ne_true) (now.symm.trans (before j lo (by omega)))
    rw [show j-1 = i by omega]
    rfl

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1))
    (k : Nat)
local notation "Q" => budget m p r
local notation "D" => generate (m+1) (budget m p r) h hh K e
local notation "plan" => Opening.plan (Program.opening (program test width r p))
local notation "A" => Opening.act (Program.opening (program test width r p)) n

theorem final_path (x : Draw P (m+1) Q h) (valid : Wide.Valid K x) (pos : 0 < k) :
    chosen D k plan x = full m p r ↔ silence test hh p x := by
  erw [on_path test width r p hh K e k x valid, full_iff, silent _ _ _ _ pos]

theorem quick_path {i : Nat} (lt : i < p) (x : Draw P (m+1) Q h) (valid : Wide.Valid K x)
    (pos : 0 < k) :
    chosen D k plan x = quick width i r ↔ silence test hh i x ∧ ¬ silence test hh (i+1) x := by
  erw [on_path test width r p hh K e k x valid, quick_iff test width r p _ lt,
    silent _ _ _ _ pos, silent _ _ _ _ pos]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
