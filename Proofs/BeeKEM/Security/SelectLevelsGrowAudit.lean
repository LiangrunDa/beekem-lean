module

public import Proofs.BeeKEM.Security.SelectLevelsGrowRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h}

open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)

variable (h k : Nat) (i : Slot q) (t : Transcript (User m))

def marked : Tick Bool :=
  (someOf t.log fun a ↦ ⟨Screen.challengeAt (i.val+1) a,4⟩).both
    (someOf t.log fun a ↦ ⟨Screen.updateAt (i.val+1) a,4⟩)

theorem marked_iff : (marked i t).value = true ↔ Screen.Marked i.val t := by
  rw [← Screen.marked_iff,marked,Tick.both_true,some_value,some_value,Bool.and_eq_true]

def audit : Tick Bool :=
  let opt := reconstruct (Evidence.separate m q h) k t
  let yes := marked i t
  let failed := opt.value.any (fun M ↦ decide (M.keep i < h))
  ⟨yes.value && failed,yes.steps + opt.steps + 6⟩

theorem audit_iff (small : (Replay.anchor t.log).value ≤ q+1) :
    EndFilter.scored (audit h k i) k t ↔ Replay.Mixed.Denied q h k i t := by
  simp only [EndFilter.scored,audit,reconstruct_value _ _ _ small,Bool.and_eq_true,marked_iff,
    Option.any_some,decide_eq_true_eq,Replay.Mixed.Denied,Screen.Accept,Evidence.byLog,and_assoc]

def auditFee (m q h : Nat) :=
  scanBound (q+1) 4 + scanBound (q+1) 4 + 1 + fee m q h + 6

theorem audit_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (audit h k i t).steps ≤ auditFee m q h := by
  have mark : (marked i t).steps ≤ scanBound (q+1) 4 + scanBound (q+1) 4 + 1 := by
    unfold marked Tick.both
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add <;> exact someOf_steps len (fun _ _ ↦ le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add mark
    (reconstruct_steps (Evidence.separate m q h) k t len views)) _

theorem audit_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ auditFee (m z) (q z) (h z)) :=
  let cost := scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 4)
  (((cost.add cost).add (PolyBound.const 1)).add (poly pm pq ph)).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow
