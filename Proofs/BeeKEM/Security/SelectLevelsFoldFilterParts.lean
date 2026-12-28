module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RosterCases

open Varying (height poly_height)
open Registration
open RosterTest
open TracePlan (InitialClear Unseen extra)
open Folded.Threshold (overdue_iff)

variable (d : Target.Selectors m q)

theorem cold_iff : RealIff q (part d 0) (cold d) := by
  intro z k pos _ t run
  rw [first_three d (by decide : (0 : Fin 4) ≠ 3) z k pos t run]
  exact and_congr_right fun hit ↦ first_iff run hit pos

theorem past_iff : RealIff q (part d 1) (past d) := by
  intro z k pos _ t run
  rw [first_three d (by decide : (1 : Fin 4) ≠ 3) z k pos t run]
  exact and_congr_right fun hit ↦ second_iff run hit pos

theorem future_iff : RealIff q (part d 2) (future d) := by
  intro z k pos _ t run
  rw [first_three d (by decide : (2 : Fin 4) ≠ 3) z k pos t run]
  exact and_congr_right fun hit ↦ third_iff run hit pos

theorem outside_iff : RealIff q (part d 3) (outside d) := by
  intro z k pos _ t run
  rw [part,overdue_iff d pos run,outside,and_assoc]
  refine and_congr_right fun hit ↦ ?_
  rw [last_iff run hit pos,Subview.check_iff run hit]
  tauto

theorem initial_parts :
    RealIff q (fun z k t ↦ part d 0 z k t ∨ part d 1 z k t ∨ part d 2 z k t) (initialHit d) := by
  intro z k pos le t run
  change (part d 0 z k t ∨ part d 1 z k t ∨ part d 2 z k t) ↔ _
  rw [cold_iff d z k pos le t run,past_iff d z k pos le t run,future_iff d z k pos le t run]
  simp only [cold,TracePlan.Cold,past,future,initialHit,Reentry.InitialHit,← and_or_left]
  refine and_congr_right fun hit ↦ ?_
  rw [← all_iff run hit pos,dark]
  tauto

theorem outside_empty {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (localRows : TracePlan.LocalPeers (d z).2.2.1 t) : ¬ outside d z k t := by
  rintro ⟨hit,clear,no⟩
  exact no ((Subview.check_iff run hit).mp ((run.local_full hit localRows).mpr clear)).2

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
