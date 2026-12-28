module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkRun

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

open PrefixClock (Token width encode read read_steps read_poly audit audit_steps audit_poly
  Report)
open Cost (Tick)

variable (pm : PolyBound m) (pq : PolyBound q)

def clocks : Grouping m q where
  size z := PrefixClock.width (m z) (q z)
  poly := PrefixClock.width_poly pm pq
  part _ k i t := PrefixClock.encode _ _ (PrefixClock.read k i t).value
  code _ k := ⟨fun i t ↦ ⟨PrefixClock.encode _ _ (PrefixClock.read k i t).value,(PrefixClock.read k i t).steps+16⟩,
    fun _ _ ↦ rfl⟩
  time := ⟨_,(read_poly (pq.add (PolyBound.const 1))).add (PolyBound.const 16),
    fun _ k _ i _ len views ↦ Nat.add_le_add_right (read_steps k i len views) 16⟩

def clockTest (d : Target.Selectors m q) : Spot.Test m q :=
  ⟨fun z k ↦ PrefixClock.audit k (d z).2.2.1,
    _,audit_poly (pq.add (PolyBound.const 1)),fun _ k _ _ len views ↦ audit_steps k _ len views⟩

theorem clock_event (d : Target.Selectors m q) :
    FinalTests.event (clockTest pq d) = shortClock d := by
  funext z k t
  exact propext PrefixClock.audit_iff

abbrev Tokens (m q : Nat → Nat) := ∀ z, Token (m z) (q z)

def decode (j : Choice (clocks pm pq)) : Tokens m q :=
  fun z ↦ (PrefixClock.encode _ _).symm (j z)

def stamp (d : Target.Selectors m q) (j : Choice (clocks pm pq)) : Spot.Test m q :=
  cell d (clocks pm pq) (clockTest pq d) j

theorem stamp_iff (d : Target.Selectors m q) (j : Choice (clocks pm pq))
    (z k : Nat) (t : Transcript (User (m z))) :
    EndFilter.scored ((stamp pm pq d j).run z k) k t ↔
      shortClock d z k t ∧ (PrefixClock.read k (d z).2.2.1 t).value = decode pm pq j z := by
  change FinalTests.event (stamp pm pq d j) z k t ↔ _
  rw [stamp,event_cell,clock_event]
  exact and_congr_right fun _ ↦ (PrefixClock.encode _ _).eq_symm_apply.symm

theorem stamp_report (d : Target.Selectors m q) (j : Choice (clocks pm pq))
    {z k : Nat} {t : Transcript (User (m z))} (log : Timing.EntryLog t.dag t.log)
    (len : t.log.length ≤ q z+1) (hit : EndFilter.scored ((stamp pm pq d j).run z k) k t) :
    Screen.Accept k (d z).2.2.1.val t ∧
      Report k (d z).2.2.1 t (decode pm pq j z) := by
  obtain ⟨bad,eq⟩ := (stamp_iff pm pq d j z k t).mp hit
  rw [← eq]
  exact ⟨bad.1,PrefixClock.report log len bad⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
