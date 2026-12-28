module

public import Proofs.BeeKEM.Security.SelectLevelsReentryPay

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

def initialHit (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Reentry.InitialHit k (d z).2.2.1

def afterInitial (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Reentry.Remainder (Varying.positive q z) k (R z) (d z).2.2.1

def rosterGap (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ initialHit d z k t ∨ afterInitial R d z k t

def rosterCovered (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Reentry.Covered (Varying.positive q z) k (R z) (d z).2.2.1

def rosterPaid (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.InitialClear k i t → TracePlan.Ordered i t ∧
        Reentry.Affordable (Varying.positive q z) k (R z) i t

def boundedReentry (r : Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → TracePlan.InitialClear k i t ∧ TracePlan.Ordered i t ∧
      ((TracePlan.members i t).card ≤ r+2 ∨
        min (TracePlan.roster i t).toLeft.card (LeafChoice.blocked k t).card +
          min (Participation.authors i t).card (LeafChoice.rotatedMembers i t).card ≤ r+2)

variable (R : Nat → Nat) (d : Target.Selectors m q)

theorem roster_iff : RealIff q (leafGap R d) (rosterGap R d) :=
  fun _ _ _ _ _ run ↦ Reentry.missed_iff run

theorem initial_between : BetweenEvents q (initialHit d) (leafGap R d) (afterInitial R d) :=
  fun _ _ _ _ _ run ↦ ⟨fun bad ↦ (Reentry.missed_iff run).mpr (.inl bad),
    (Reentry.missed_iff run).mp⟩

theorem after_sub : RealSub q (afterInitial R d) (exceptFor (rosterPaid R d)) := by
  intro z k _ _ t run bad paid
  obtain ⟨order,cheap⟩ := paid bad.1 bad.2.1 bad.2.2.1
  have high := ((Reentry.ordered_remainder run order).mp bad).2.2.2
  exact high.not_ge (Reentry.price_le run bad.1 bad.2.2.1 order cheap)

theorem roster_sub : RealSub q (leafGap R d) (exceptFor (rosterCovered R d)) :=
  fun _ _ _ _ _ run bad ok ↦ Reentry.no_miss run ok bad

theorem bounded_roster (r : Nat) :
    RealSub q (leafGap (fun _ ↦ r+1) d) (exceptFor (boundedReentry r d)) := by
  intro z k _ _ t run bad ok
  refine Reentry.no_miss run ?_ bad
  intro hit _
  obtain ⟨clear,order,size⟩ := ok hit
  exact ⟨clear,order,size.imp_right Or.inl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
