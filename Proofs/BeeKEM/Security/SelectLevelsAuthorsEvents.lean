module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsBetween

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

open Participation (Safe Bounded Excess Denied Within)

def authorCheck (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Participation.Safe (Varying.positive q z) k (R z) (d z).2.2.1

def boundedAuthors (r : Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t → Participation.Bounded r (d z).2.2.1 t

def excess (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Excess (Varying.positive q z) k (R z) (d z).2.2.1

def affordable (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.CheckedOld hh k i t → Within hh k (R z) i t

variable (R : Nat → Nat) (d : Target.Selectors m q)

theorem author_sub : RealSub q (leafGap R d) (exceptFor (authorCheck R d)) :=
  fun _ _ pos _ _ run lost safe ↦ Participation.no_miss run pos safe lost

theorem bounded_sub (r : Nat) :
    RealSub q (leafGap (fun _ ↦ 2*r+1) d) (exceptFor (boundedAuthors r d)) :=
  fun _ _ pos _ _ run lost safe ↦ Participation.no_miss run pos
    (Participation.bounded_safe safe) lost

theorem excess_sub : RealSub q (excess R d) (exceptFor (affordable R d)) :=
  fun _ _ pos _ _ run lost safe ↦ lost.2.2.2.not_ge
    (Participation.within_le run pos lost.1 (safe lost.1 lost.2.1 lost.2.2.1))

theorem denied_overdue (z k : Nat) (pos : 1 ≤ k) (t : Transcript (User (m z)))
    (log : Timing.EntryLog t.dag t.log) :
    Denied (Varying.positive q z) k (d z).2.2.1 t ↔ overdue d z k t := by
  rw [overdue,TracePlan.expired,← TracePlan.band_iff log pos,TracePlan.Above,Denied]
  refine and_congr_right fun hit ↦ ?_
  rw [TracePlan.checked_iff_le log.toActual hit,not_le]

theorem excess_between : BetweenEvents q (overdue d) (leafGap R d) (excess R d) := by
  intro z k pos _ t run
  have eq := denied_overdue d z k pos t run.log
  exact ⟨fun bad ↦ (Participation.missed_iff run).mpr (.inl (eq.mpr bad)),
    fun bad ↦ ((Participation.missed_iff run).mp bad).imp_left eq.mp⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
