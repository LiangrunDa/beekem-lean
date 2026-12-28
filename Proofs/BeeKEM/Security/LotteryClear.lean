module

public import Proofs.BeeKEM.Security.LotteryBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)
open Cover (mask touched prior of_update of_initial of_leak)

def clear (q k : Nat) (t : Transcript (User m)) : Bool :=
  (List.finRange (q+1)).all fun i ↦ !Screen.judge k i.val t || Scan.walletClear t.dag t.log k i

theorem clear_iff (t : Transcript (User m)) :
    clear q k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t →
      (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  simp only [clear, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Scan.walletClear, Scan.outsideWallet_iff, ← Screen.judge_iff]
  apply forall_congr'
  intro i
  cases Screen.judge k i.val t <;> simp

theorem outside_iff (t : Transcript (User m)) :
    Residual.outside (clear q k) k t ↔
      ∃ i : Slot q, Screen.Accept k i.val t ∧
        ¬ ∃ R : Mask m q, R.row i = true ∧ R.Rostered t.dag t.log ∧ R.OutsideWallet t.log k := by
  simp only [Residual.outside, Bool.eq_false_iff, Ne, clear_iff, ← rosterLeast_wallet_iff]
  push Not
  exact ⟨fun h ↦ h.2, fun ⟨i,sc,miss⟩ ↦ ⟨sc.1, i, sc, miss⟩⟩

theorem clear_of_timely (t : Transcript (User m)) (log : Timing.Actual t.dag t.log)
    (ok : Residual.timely q k t = true) : clear q k t = true := by
  refine (clear_iff t).mpr fun i sc ↦ ?_
  have time := (Residual.timely_iff k t).mp ok i sc
  exact rosterLeast_wallet (least_required _ _ _).rostered (least_active ..)
    (time.outsideWallet log sc.1.1 sc.2.1 sc.2.2)

variable {i j : Slot q} {g : DAG} {qs : List (Query (User m))} {b : User m}
    {r : CoveringArray.Row (Coord m q)}

theorem prior (mark : (mask i r).row j = true) : j ≤ i := by
  by_contra out
  simp [mask, ne_of_gt (lt_of_not_ge out), not_lt.mpr (not_le.mp out).le] at mark

theorem row (eq : Agrees (touched i qs) (value (rosterLeast g qs i)) r) (le : j ≤ i)
    (up : Query.update b (j.val+1) ∈ qs) :
    (mask i r).row j = (rosterLeast g qs i).row j := by
  rcases le.eq_or_lt with same | lt
  · subst j
    simp [mask, rosterLeast_active]
  · simp only [mask, ite_eq_right lt.ne, ite_eq_left lt]
    exact eq _ (of_update lt up)

theorem rostered (eq : Agrees (touched i qs) (value (rosterLeast g qs i)) r) :
    (mask i r).Rostered g qs := by
  intro j mark
  have le := prior mark
  constructor
  · intro u need
    have copy := need.1
    obtain ⟨a,sent,_⟩ := copy
    have active : (rosterLeast g qs i).row j = true := (row eq le sent).symm.trans mark
    exact (eq _ (of_initial le need.1)).trans ((rosterLeast_rostered g qs i j active).1 u need)
  · intro p dep
    have copy := dep
    obtain ⟨a,b,up,_,_,rot,_⟩ := copy
    have active : (rosterLeast g qs i).row j = true := (row eq le up).symm.trans mark
    exact (row eq (dep.lt.le.trans le) rot).trans ((rosterLeast_rostered g qs i j active).2 p dep)

theorem outside (eq : Agrees (touched i qs) (value (rosterLeast g qs i)) r)
    (ok : (rosterLeast g qs i).OutsideWallet qs k) :
    (mask i r).OutsideWallet qs k := by
  intro x s leak
  obtain ⟨a,p⟩ := ok x s leak
  constructor
  · intro h
    have same : (mask i r).initial x = (rosterLeast g qs i).initial x := eq _ (of_leak leak)
    exact a (same.symm.trans h)
  · intro j mark seen up
    exact p j ((row eq (prior mark) up).symm.trans mark) seen up

def places (m q : Nat) : Spots m q := fun j t ↦ touched j t.log

def reference (m q : Nat) : Pattern m q := fun j t ↦ rosterLeast t.dag t.log j

def guess (m q d k : Nat) : Design m q k (size m q d) (copies m q) :=
  draw d k (clear q k) (places m q) (reference m q)

theorem sound (m q d k : Nat) : Sound (guess m q d k) := by
  intro j a t _ sc ok yes
  have pass : clear q k t = true := (Bool.and_eq_true _ _ |>.mp ok).1
  have agree : Agrees (touched j t.log) (value (rosterLeast t.dag t.log j))
      (fun c ↦ seedEquiv m q d a (.inl c)) := CoveringArray.agrees_of_hit yes
  exact ⟨rostered agree, outside agree ((clear_iff t).mp pass j sc)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
