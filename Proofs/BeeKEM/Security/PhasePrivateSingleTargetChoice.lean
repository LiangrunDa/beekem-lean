module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetSizes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

variable {m q d j : Nat} {R X : Type}

abbrev Choice (m q : Nat) := User m × Wide.Slot q × Wide.Slot q × Wide.Slot q

def slot (q a : Nat) : Wide.Slot q := ⟨min a q,Nat.lt_succ_of_le (min_le_right _ _)⟩

def key (q j : Nat) (v : ViewState (User m)) : Request (User m) → Choice m q
  | .challenge u c => (u,slot q (c-1),slot q (op v.1 u c-1),slot q j)
  | _ => (0,0,0,0)

def plan (m q : Nat) (R : Type) :
    Route.Plan (User m) R (Nat × ViewState (User m)) (Choice m q) where
  boot _ := ⟨(0,none,∅),3⟩
  step x r _ := ⟨(x.1+1,advance x.2 r),24⟩
  key x r := ⟨key q x.1 x.2 r,32⟩

theorem paid (i : Choice m q) : ((plan m q R).policy i).Within (q+1) 36 where
  boot _ := by change 3 ≤ 36; decide
  step _ _ _ _ _ _ _ := by change 24 ≤ 36; decide
  allow _ _ _ _ r := by
    simp only [Route.Plan.policy,Route.Plan.admit,plan]
    split
    · decide
    · change 35 ≤ 36; decide

variable (i : Choice m q)

def Required (j : Nat) (v : ViewState (User m)) (r : Request (User m)) : Prop :=
  ∀ u c, r = .challenge u c →
    allow v r = true ∧ u = i.1 ∧ c = i.2.1.val+1 ∧
    op v.1 u c = i.2.2.1.val+1 ∧ j = i.2.2.2.val

def Fixed (j : Nat) (v : ViewState (User m)) : Strategy (User m) R → Prop
  | .stop _ => True
  | .ask r next => Required i j v r ∧ ∀ y, Fixed (j+1) (advance v r) (next y)

def Before (A : Game.Player (User m) R) :=
  ∀ y, Fixed i 0 (none,∅) (A y)

theorem cut {v : ViewState (User m)} {a b : Strategy (User m) R}
    (sub : Cut a b) (ok : Fixed i j v a) : Fixed i j v b := by
  induction sub generalizing v j with
  | stop => trivial
  | ask _ ih =>
    rw [Fixed] at ok ⊢
    exact ⟨ok.1,fun y ↦ ih y (ok.2 y)⟩

theorem fixed {v : ViewState (User m)} {a : Strategy (User m) R}
    (ok : Sizes v.1 j) (lim : a.Within d) (len : j+d ≤ q+1)
    (valid : (check _ _).Kept true v a)
    (lock : (plan m q R).Kept i (j,v) a) :
    Fixed i j v a := by
  induction a generalizing v j d with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Route.Plan.Kept] at valid lock
      rw [Fixed]
      refine ⟨?_,fun y ↦ ih y (ok.step r) (lim y) (by omega)
        (valid.2 y) (lock.2 y)⟩
      intro u c eq
      subst r
      have yes : allow v (.challenge u c) = true := valid.1.resolve_left (by simp [Request.cost])
      have exactKey : key q j v (.challenge u c) = i := lock.1.resolve_left (by simp [Request.cost])
      obtain ⟨pc,bc,pi,bi⟩ := limited ok yes
      rw [← exactKey]
      simp only [key,slot]
      exact ⟨yes,trivial,by omega,by omega,by omega⟩

theorem before {A : Game.Player (User m) R} (lim : Game.QueryBound A (q+1))
    (valid : (check _ _).Locked true A) (lock : (plan m q R).Locked i A) : Before i A :=
  fun y ↦ fixed i empty (lim y) (by omega) (valid y) (lock y)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
