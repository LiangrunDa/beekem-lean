module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

open TracePlan (members people LocalPeers)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem account_iff (f : User m → Bool) :
    Covers ((policy i (fun a ↦ f a.1)).atLog t) hh k i t ↔
      (∀ b, active hh i t b → f b = true) ∧ (∀ b, overdue k i t b → f b = false) := by
  rw [fit_iff run hit]
  constructor
  · intro yes
    constructor
    · intro b on
      obtain ⟨u,m⟩ := exists_positive run on
      exact yes (b,u) true m
    intro b off
    obtain ⟨u,m⟩ := exists_negative run off
    exact yes (b,u) false m
  rintro ⟨yes,no⟩ a (_|_) h
  · exact no a.1 (negative run h)
  exact yes a.1 ⟨a.2.val,h⟩

theorem exists_account :
    (∃ f : User m → Bool, Covers ((policy i (fun a ↦ f a.1)).atLog t) hh k i t) ↔
      ∀ b, active hh i t b → ¬overdue k i t b := by
  classical
  constructor
  · rintro ⟨f,ok⟩ b yes no
    obtain ⟨on,off⟩ := (account_iff run hit f).mp ok
    exact Bool.noConfusion ((on b yes).symm.trans (off b no))
  intro good
  let f := fun b ↦ decide (active hh i t b)
  refine ⟨f,(account_iff run hit f).mpr ?_⟩
  exact ⟨fun _ h ↦ decide_eq_true h,fun b no ↦ decide_eq_false fun h ↦ good b h no⟩

theorem exists_local (vis : LocalPeers i t) :
    (∃ f : User m → Bool, Covers ((policy i (fun a ↦ f a.1)).atLog t) hh k i t) ↔
      ∀ b ∈ members i t, ∀ s, Query.compromise b s ∈ t.log →
        k ≤ Scan.later t.log s b (PrefixClock.cut t i b s) := by
  rw [exists_account run hit]
  simp only [active_iff run hit.2.2 vis,overdue,not_exists,not_and,not_lt]

theorem from_history (f : User m → Bool)
    (on : ∀ b ∈ people i t, f b = true) (off : ∀ b, overdue k i t b → f b = false) :
    Covers ((policy i (fun a ↦ f a.1)).atLog t) hh k i t :=
  (account_iff run hit f).mpr ⟨fun b h ↦ on b (active_people run hit.2.2 h),off⟩

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
