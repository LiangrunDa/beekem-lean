module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewExact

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

namespace Threshold

open Renewal
open Cuts (Full price)
open TracePlan (InitialClear Unseen LocalPeers members)

variable (d : Target.Selectors m q)

def renewConflict : PublicEvent m := fun z k ↦ Renewal.Conflict k (d z).2.2.1

theorem renew_iff : RealIff q (initialHit d) (renewConflict d) :=
  fun _ _ pos _ _ run ↦ Renewal.initial_hit run pos

theorem renew_duo (few : ∀ z, m z ≤ 1) :
    RealIff q (rest d (fun z ↦ q z+1)) (renewConflict d) :=
  fun z k pos le t run ↦ (duo_exact d few z k pos le t run).trans (Renewal.initial_hit run pos)

theorem cold_rest (L : Nat → Nat) : RealSub q (cold d) (rest d L) := by
  intro z k pos le t run skip
  exact (between_initial d L z k pos le t run).1 (cold_hit pos skip)

def renewFailure (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  (Screen.Accept k i.val t ∧ ¬ Unseen i t ∧ Renewal.Discrepancy k i t) ∨ scopeFailure d L z k t

theorem between_renewal (L : Nat → Nat) :
    BetweenEvents q (cold d) (rest d L) (renewFailure d L) := by
  intro z k pos le t run
  refine ⟨cold_rest d L z k pos le t run,fun miss ↦ ?_⟩
  rcases (between_scope d L z k pos le t run).2 miss with first|other
  · obtain ⟨hit,bad⟩ := (renew_iff d z k pos le t run).mp first
    by_cases dark : Unseen (d z).2.2.1 t
    · exact .inl ⟨hit,dark⟩
    exact .inr (.inl ⟨hit,dark,bad.resolve_left dark⟩)
  exact .inr (.inr other)

theorem renewal_disjoint (L : Nat → Nat) : RealSub q (renewFailure d L) (exceptFor (cold d)) := by
  intro z k pos _ t _
  rintro (⟨_,clear,_⟩ | ⟨_,clear,_⟩) bad
  · exact clear bad.2
  exact (cold_hit pos bad).2 clear

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
