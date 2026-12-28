module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsPaid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open LeafChoice (price blocked)
open TracePlan (required recent chosen stale ReadyView Regular Unseen)

variable {t : Transcript (User m)} {i j : Slot q} {b : User m} {s : View}
    {k R : Nat} {hh : 0 < h}

open Replay (RealLog)
open TracePlan (CheckedOld SingleEntry Visible)
open LeafChoice (missed)

def Within (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  price hh k i t ≤ R ∨
  (blocked k t).card + (authors i t).card + (stale hh i t).toRight.card ≤ R+1 ∨
  (Prepared i t ∧ 2*(authors i t).card + (stale hh i t).toRight.card ≤ R+1) ∨
  (SingleEntry t ∧ 2*(authors i t).card + (silent i t).card + (stale hh i t).toRight.card ≤ R+1) ∨
  (Regular i t ∧ 2*(authors i t).card + (silent i t).card ≤ R+1)

def Safe (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    Within hh k R i t ∧ (CheckedOld hh k i t ∨
      (Prepared i t ∧ stale hh i t = ∅) ∨ (Regular i t ∧ ¬ Unseen i t))

def Denied (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ CheckedOld hh k i t

def Excess (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    CheckedOld hh k i t ∧ R < price hh k i t

theorem bounded_safe {r : Nat} (ok : Screen.Accept k i.val t → Bounded r i t) :
    Safe hh k (2*r+1) i t := by
  intro hit _
  obtain ⟨reg,vis,le⟩ := ok hit
  refine ⟨.inr (.inr (.inr (.inr ⟨reg,?_⟩))),.inr (.inr ⟨reg,vis.not_unseen i⟩)⟩
  simp only [silent,blind_empty vis,empty_sdiff,card_empty,add_zero]
  omega

theorem denied_not_free (denied : Denied hh k i t) :
    ¬ (Profile.entire m q).OutsideWallet t.log k :=
  fun all ↦ denied.2 (TracePlan.checked_old (all.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))

variable (run : RealLog q hh k t)
include run

theorem missed_iff : missed hh k R i t ↔ Denied hh k i t ∨ Excess hh k R i t := by
  constructor
  · intro bad
    by_cases yes : CheckedOld hh k i t
    · exact .inr ⟨bad.1,bad.2.1,yes,bad.2.2.resolve_left (not_not.mpr
        ((run.checked bad.1).mpr yes))⟩
    exact .inl ⟨bad.1,yes⟩
  rintro (denied|extra)
  · exact ⟨denied.1,denied_not_free denied,.inl (mt (run.checked denied.1).mp denied.2)⟩
  exact ⟨extra.1,extra.2.1,.inr extra.2.2.2⟩

variable (pos : 0 < k)
include pos

theorem within_le (hit : Screen.Accept k i.val t) (ok : Within hh k R i t) :
    price hh k i t ≤ R := by
  rcases ok with paid|le|⟨ready,le⟩|⟨once,le⟩|⟨reg,le⟩
  · exact paid
  · exact Nat.le_of_succ_le_succ ((price_authors hh hit).trans le)
  · exact Nat.le_of_succ_le_succ ((price_prepared run hit ready).trans le)
  · exact Nat.le_of_succ_le_succ ((price_once run hit pos once).trans le)
  exact Nat.le_of_succ_le_succ ((price_regular run hit pos reg).trans le)

theorem no_miss (ok : Safe hh k R i t) : ¬ missed hh k R i t := by
  intro bad
  obtain ⟨paid,safe⟩ := ok bad.1 bad.2.1
  have no := bad.2.2.resolve_right (within_le run pos bad.1 paid).not_gt
  rcases safe with good | ⟨prep,empty⟩ | ⟨reg,seen⟩
  · exact no ((run.checked bad.1).mpr good)
  · exact no ((run.checked bad.1).mpr (prepared_checked prep empty))
  exact no ((run.full bad.1 reg pos).mpr seen)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation
