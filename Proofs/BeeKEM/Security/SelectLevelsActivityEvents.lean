module

public import Proofs.BeeKEM.Security.SelectLevelsActivityTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Traffic

open Replay.Ranked (adds)
open LeafChoice (blocked)
open Participation (silent)

variable {R : Nat → Nat} (d : Target.Selectors m q)

def budget (lg : Cover.Logarithmic R) : IntervalBudget where
  amount z := 2^(4*(R z+1))
  poly := by
    have pow := Phase.Learning.BatchFit.Many.Meter.pow_poly
      ((Cover.log_iff.mp lg).mul (PolyBound.const 2)) 4
    simpa only [Nat.mul_comm 4 _,pow_mul,pow_succ] using pow
  pos _ := by positivity

def billed (d : Target.Selectors m q) (R : Nat → Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Shapes.needs d z k t → TracePlan.CheckedOld (Varying.positive q z) k i t →
      4*adds t (i.val+1) + (blocked k t).card + (Activity.earlier i t).card ≤ 4*R z+1

def bounded (d : Target.Selectors m q) (R : Nat → Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Shapes.needs d z k t → TracePlan.Regular i t ∧ ¬ TracePlan.Unseen i t ∧
      4*adds t (i.val+1) + 2*(Activity.earlier i t).card + (silent i t).card ≤ 4*R z

def basic (d : Target.Selectors m q) (R : Nat → Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Shapes.needs d z k t → TracePlan.Regular i t ∧ TracePlan.Visible t ∧
      adds t (i.val+1) + (Activity.earlier i t).card ≤ R z

theorem basic_bounded : RealSub q (exceptFor (bounded d R)) (exceptFor (basic d R)) := by
  intro z k _ _ t _ bad yes
  apply bad
  intro need
  obtain ⟨reg,visible,few⟩ := yes need
  refine ⟨reg,visible.not_unseen _,?_⟩
  simp only [silent,Participation.blind_empty visible,Finset.empty_sdiff,Finset.card_empty]
  omega

theorem bounded_billed : RealSub q (exceptFor (billed d R)) (exceptFor (bounded d R)) := by
  intro z k pos _ t run bad yes
  apply bad
  intro need _
  obtain ⟨reg,_,few⟩ := yes need
  have le := Activity.blocked_count run.log need.1 pos reg.1
  omega

theorem reviewed : RealSub q (overdue d) (exceptFor (bounded d R)) := by
  intro z k pos _ t run bad yes
  have denied := (denied_overdue d z k pos t run.log).mpr bad
  obtain ⟨reg,seen,_⟩ := yes ⟨denied.1,Participation.denied_not_free denied⟩
  exact denied.2 ((run.checked denied.1).mp ((run.full denied.1 reg pos).mpr seen))

theorem paid (lg : Cover.Logarithmic R) :
    RealSub q (exceptFor ((budget lg).fits d)) (exceptFor (billed d R)) := by
  intro z k _ _ t run bad yes
  apply bad
  intro hit wallet top
  have le := yes ⟨hit,wallet⟩ top
  refine (Activity.fee_adds run hit).trans ?_
  change _ ≤ 2^(4*(R z+1))
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem between (pm : PolyBound m) (pq : PolyBound q) (lg : Cover.Logarithmic R) :
    BetweenEvents q (overdue d)
      (((budget lg).refs pm pq).pending (.full (fun _ ↦ 1)) d) (exceptFor (billed d R)) := by
  intro z k pos le t run
  obtain ⟨a,b⟩ := (budget lg).between pm pq (fun _ ↦ 1) d z k pos le t run
  exact ⟨a,fun miss ↦ (b miss).imp_right (paid d lg z k pos le t run)⟩

end Traffic

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
