module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsTransfer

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

def Prepared (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ b, b ∉ authors i t → ∀ s, Query.compromise b s ∈ t.log → ReadyView i t b s

theorem prepared_of_visible (log : Timing.EntryLog t.dag t.log)
    (once : SingleEntry t) (vis : Visible t) : Prepared i t :=
  fun b _ s leak ↦ ⟨vis b s leak,(((once b).joined_first log).in_order
    (log.positive b s leak)).before _ _⟩

theorem prepared_checked (prepared : Prepared i t) (no : stale hh i t = ∅) :
    CheckedOld hh k i t := by
  intro b s leak
  refine ⟨?_,fun j old ↦ ?_⟩
  · rintro (old | ⟨on,notReady⟩)
    · rw [no] at old
      exact (notMem_empty _ old).elim
    have latest : Sum.inl b ∈ recent i t := by
      by_contra prev
      have mem : Sum.inl b ∈ stale hh i t :=
        TracePlan.mem_stale.mpr ⟨by simp,on,prev⟩
      rw [no] at mem
      exact notMem_empty _ mem
    exact (notReady (prepared _ (initial_iff.mp latest) s leak)).elim
  rw [no] at old
  exact (notMem_empty _ old).elim

variable (run : RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem prepared_bound (prepared : Prepared i t) :
    blocked k t ⊆ authors i t := by
  intro b mem
  by_contra no
  obtain ⟨s,leak,notReady⟩ := blocked_outside run.log.toActual hit mem no
  exact notReady (prepared b no s leak)

theorem price_prepared (prepared : Prepared i t) :
    price hh k i t + 1 ≤ 2*(authors i t).card + (stale hh i t).toRight.card := by
  have le := card_le_card (prepared_bound run hit prepared)
  have size := price_authors hh hit
  omega

variable (pos : 0 < k)
include pos

theorem price_once (once : SingleEntry t) :
    price hh k i t + 1 ≤
      2*(authors i t).card + (silent i t).card + (stale hh i t).toRight.card := by
  have le := blocked_card run.log hit pos once
  have size := price_authors hh hit
  omega

theorem price_regular (reg : Regular i t) :
    price hh k i t + 1 ≤ 2*(authors i t).card + (silent i t).card := by
  have le := price_once run hit pos reg.1
  have empty : (stale hh i t).toRight = ∅ := by ext j; simp [run.no_stale hit reg]
  simpa only [empty,card_empty,add_zero] using le

def Bounded (r : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Regular i t ∧ Visible t ∧ (authors i t).card ≤ r+1

theorem bounded_price {r : Nat} (ok : Bounded r i t) :
    price hh k i t ≤ 2*r+1 := by
  have le := price_regular run hit pos ok.1
  simp only [silent,blind_empty ok.2.1,empty_sdiff,card_empty,add_zero] at le
  have size := ok.2.2
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation
