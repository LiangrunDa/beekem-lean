module

public import Proofs.BeeKEM.Security.PhasePrivateWindowExtraValue
public import Proofs.BeeKEM.Security.PhaseCostStage
public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketCoins

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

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

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

section Tree

variable {U R : Type} {P : Suite} {lo hi j k n Q N b : Nat}

def Within : Strategy U R → Nat → Prop
  | .stop _, _ => True
  | .ask req next, c => req.cost ≤ c ∧ ∀ reply, Within (next reply) (c-req.cost)

def Once (A : Game.Player U R) := ∀ x, Within (A x) 1

theorem sent (r : Request U) :
    (send lo hi j r).cost = if lo ≤ j ∧ j < hi then r.cost else 0 := by
  by_cases h : lo ≤ j ∧ j < hi <;> cases r <;> simp [send,h,Request.cost]

theorem step (r : Request U) (fit : hi - max lo j ≤ b) :
    (send lo hi j r).cost ≤ b ∧
    hi - max lo (j+r.cost) ≤ b - (send lo hi j r).cost := by
  have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
  rw [sent]
  split <;> omega

variable [DecidableEq U]

theorem wrapped (p : Fin lo → Bits n) (g : Seen U P) (xs : List (Query U))
    (A : Play U P n) (fit : hi - max lo j ≤ b) :
    Within (Phase.wrap k hi p g xs j A) b := by
  induction A generalizing g xs j b with
  | stop => simp [Phase.wrap,Within]
  | ask r next ih =>
    rw [Phase.wrap,Within]
    obtain ⟨le,left⟩ := step r fit
    exact ⟨le,fun _ ↦ ih _ _ _ left⟩

theorem once (J : Partition Q N) (tiny : ∀ i, J.right i - J.left i ≤ 1)
    (k : Nat) (d : Phase.Seed n N Q) (A : Player U P n) :
    Once (Phase.stage J k d A) := by
  intro x
  unfold Phase.stage Phase.segment Phase.player
  apply wrapped
  rw [max_eq_left (Nat.zero_le _)]
  exact tiny _

end Tree

def schedule (q : Nat) : Partition (q+1) (half q) where
  ends i := min i (q+1)
  positive := (Nat.succ_pos q).trans_le (up q)
  ordered _ _ le := min_le_min le le_rfl
  start := Nat.zero_min _
  finish := min_eq_right (up q)

theorem tiny (q : Nat) (i : Fin (half q)) :
    (schedule q).right i - (schedule q).left i ≤ 1 := by
  simp only [Partition.right,Partition.left,schedule]
  omega

def program (q : Nat) : Phase.Meter.Schedule (schedule q) where
  load i := ⟨Phase.Meter.segment (schedule q) i,8⟩
  correct _ := rfl

theorem within (q : Nat) : (program q).Within 8 := fun _ ↦ le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
