module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsLocal
public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows

open IdealSecret SingleChallenge MeasureTheory Wide
open Phase.Learning.BatchFit.Prune.Sampling
open Growing.All (People)
open Phase.Learning.BatchFit.Prune.Polar.Stagger (Dispatch)

variable {m q r d k n : Nat} {P : Suite} {Ω : Type}

theorem empty_exception (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (C : Dispatch P n m) (q : Nat) :
    exceptional D f k (C.machine.player (q+1)) q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hit
  exact Bool.false_ne_true ((no_stops D f k x (fun _ ↦ false) C q).2.symm.trans hit)

theorem empty_omission (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (C : Dispatch P n m) (q : Nat) (b : Bool) :
    omitted D f k (C.machine.player (q+1)) q b = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hit
  exact Bool.false_ne_true (hit.1.symm.trans (no_stops D f k x (fun _ ↦ b) C q).1)

variable (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

def watched (stop : Bool) (branch : Circle.Mark m)
    (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :=
  let q := Circle.budget m r d
  let C := Circle.dispatch P n m r d branch
  (D.derived f).game.run (guarded q (C.machine.player (q+1)) stop) k w ω

theorem watched_eq (stop : Bool) (branch : Circle.Mark m)
    (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    watched D f k r d stop branch w ω = Circle.play D f k r d branch w ω := by
  simp only [watched]
  rw [preserved,(Circle.fits P n m r d branch).player,Circle.play]

structure Verified (q k : Nat) (t : Transcript (User m)) : Prop where
  passes : Passes q t.log
  keeps : (audit q t.log).value = true
  quiet : (stopped q k t.log).value = false

theorem circle (stop : Bool) (branch : Circle.Mark m) (w : Nat → Bool)
    (ω : Coins Ω (Bits (n+1))) :
    let t := watched D f k r d stop branch w ω
    Circle.Parallel k r d t ∧ Verified (Circle.budget m r d) k t := by
  dsimp only
  rw [watched_eq]
  refine ⟨Circle.parallel ..,⟨of_routes D f k ω w _ _ (Circle.dispatch P n m r d branch).routes,
    ?_,?_⟩⟩
  all_goals
    have ok := no_stops D f k ω w (Circle.dispatch P n m r d branch) (Circle.budget m r d)
    rw [(Circle.fits P n m r d branch).player] at ok
    first | exact ok.1 | exact ok.2

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem circle_chance (stop : Bool) (a : People m) (b : Bool) (wait : 0 < k ∧ k ≤ r) :
    (law μ (uniform (n+1))).real
      {ω | let t := watched D f k r d stop none (fun _ ↦ false) ω
           Circle.Branch k r d a b t ∧ Verified (Circle.budget m r d) k t} = 1/4 := by
  refine Eq.trans ?_ (Circle.ideal_branch μ D f k r d a b wait)
  apply congrArg
  ext ω
  exact (and_iff_left (circle D f k r d stop none (fun _ ↦ false) ω).2).trans
    (by rw [watched_eq]; rfl)

omit [MeasurableSpace Ω] in
theorem circle_witness (stop : Bool) (a : People m) (b : Bool) (wait : 0 < k ∧ k ≤ r)
    (x : Ω) :
    let ω : Coins Ω (Bits (n+1)) := (x,fun i _ ↦ if i = 2*a.val then b else true)
    let t := watched D f k r d stop none (fun _ ↦ false) ω
    Circle.Branch k r d a b t ∧ Verified (Circle.budget m r d) k t := by
  intro ω t
  refine ⟨?_,(circle D f k r d stop none (fun _ ↦ false) ω).2⟩
  dsimp only [t]
  rw [watched_eq,← Circle.split_score,Circle.ideal]
  have ne : Circle.rounds m d ≠ 2*a.val := by
    have lt : a.val < m+2 := a.isLt
    unfold Circle.rounds
    omega
  exact ⟨wait,by simp [Circle.vote,ω,ne]⟩

end Observe.Windows

end Proofs.BeeKEM.Security.Live.Agreement
