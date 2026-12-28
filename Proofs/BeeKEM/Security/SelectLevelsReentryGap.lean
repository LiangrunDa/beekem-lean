module

public import Proofs.BeeKEM.Security.SelectLevelsReentryPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Reentry

open TracePlan (InitialClear ExtraClear roster extra chosen required Ordered)
open LeafChoice (missed)
open Replay (RealLog)

variable {hh : 0 < h} {i : Slot q} {k R : Nat} {t : Transcript (User m)}

def InitialHit (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ InitialClear k i t

def Remainder (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    InitialClear k i t ∧
      (¬ ExtraClear hh k i t ∨ R < cost hh k i t (roster i t ∪ extra hh i t))

theorem separate (first : InitialHit k i t) (second : Remainder hh k R i t) : False :=
  first.2 second.2.2.1

theorem clear_of_entire (all : (Profile.entire m q).OutsideWallet t.log k) :
    InitialClear k i t :=
  TracePlan.initial_clear_iff.mpr fun b _ s leak ↦ (all b s leak).1 rfl

variable (run : RealLog q hh k t)
include run

theorem coordinates (up : IsUpdate t.log (i.val+1)) :
    roster i t ∪ extra hh i t = chosen (required hh i t) := by
  rw [extra,union_sdiff_self_eq_union,union_eq_right.mpr (run.roster_required up)]

theorem missed_iff :
    missed hh k R i t ↔ InitialHit k i t ∨ Remainder hh k R i t := by
  constructor
  · rintro ⟨hit,wallet,bad⟩
    by_cases initial : InitialClear k i t
    · right
      refine ⟨hit,wallet,initial,?_⟩
      by_cases rest : ExtraClear hh k i t
      · have full := (run.full_roster hit).mpr ⟨initial,rest⟩
        rw [coordinates run hit.2.2,← run.price_chosen hit.2.2 full]
        exact .inr (bad.resolve_left (not_not.mpr full))
      exact .inl rest
    exact .inl ⟨hit,initial⟩
  rintro (⟨hit,no⟩ | ⟨hit,wallet,_,bad⟩)
  · exact ⟨hit,fun all ↦ no (clear_of_entire all),
      .inl fun full ↦ no ((run.full_roster hit).mp full).1⟩
  refine ⟨hit,wallet,or_iff_not_imp_left.mpr fun ok ↦ ?_⟩
  have full := not_not.mp ok
  rw [run.price_chosen hit.2.2 full,← coordinates run hit.2.2]
  exact bad.resolve_left (not_not.mpr ((run.full_roster hit).mp full).2)

theorem ordered_remainder (order : Ordered i t) :
    Remainder hh k R i t ↔ Screen.Accept k i.val t ∧
      ¬ (Profile.entire m q).OutsideWallet t.log k ∧ InitialClear k i t ∧
        R < cost hh k i t (roster i t) := by
  unfold Remainder
  refine and_congr_right fun hit ↦ ?_
  have no := run.ordered_extra hit.2.2 order
  rw [or_iff_right (not_not.mpr (TracePlan.extra_clear_empty (k := k) no)),no,union_empty]

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
