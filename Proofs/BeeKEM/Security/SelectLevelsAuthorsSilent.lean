module

public import Proofs.BeeKEM.Security.SelectLevelsAuthors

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

open Common.Pack (Labeling)

def blind (t : Transcript (User m)) :=
  (((Scan.leaks t.log).filter fun z ↦ !(Scan.sawUpdate t.log z.2)).map Prod.fst).toFinset

def silent (i : Slot q) (t : Transcript (User m)) := blind t \ authors i t

theorem mem_blind : b ∈ blind t ↔ ∃ s, Query.compromise b s ∈ t.log ∧
    ¬ ∃ o ∈ s, IsUpdate t.log o := by
  simp only [blind,List.mem_toFinset,List.mem_map,Prod.exists,List.mem_filter,
    Scan.mem_leaks,Bool.not_eq_true',← Bool.not_eq_true,Scan.sawUpdate_iff]
  simp

theorem blind_blocked (pos : 0 < k) (t : Transcript (User m)) : blind t ⊆ blocked k t := by
  intro b mem
  obtain ⟨s,leak,no⟩ := mem_blind.mp mem
  refine mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr fun on ↦ ?_⟩
  have le := Labeling.permitted_initial.mp on s leak
  rw [TracePlan.no_later no] at le
  exact pos.not_ge le

theorem blind_empty (vis : TracePlan.Visible t) : blind t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b mem
  obtain ⟨s,leak,no⟩ := mem_blind.mp mem
  exact no (vis b s leak)

theorem blocked_outside (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (mem : b ∈ blocked k t) (out : b ∉ authors i t) :
    ∃ s, Query.compromise b s ∈ t.log ∧ ¬ ReadyView i t b s := by
  by_contra! ready
  have yes := Labeling.permitted_initial (q := 0) (k := k) (v := t) (x := b) |>.mpr
    (fun s leak ↦ TracePlan.enough_initial log hit leak (initial_iff.mpr out) (ready s leak))
  exact Bool.noConfusion (yes.symm.trans (mem_filter.mp mem).2)

theorem blocked_eq (log : Timing.EntryLog t.dag t.log)
    (hit : Screen.Accept k i.val t) (pos : 0 < k) (once : TracePlan.SingleEntry t) :
    blocked k t \ authors i t = silent i t := by
  refine Subset.antisymm ?_ (sdiff_subset_sdiff (blind_blocked pos t) (Subset.refl _))
  intro b mem
  obtain ⟨denied,out⟩ := mem_sdiff.mp mem
  obtain ⟨s,leak,no⟩ := blocked_outside log.toActual hit denied out
  have order := ((once b).joined_first log).in_order (log.positive b s leak)
  exact mem_sdiff.mpr ⟨mem_blind.mpr ⟨s,leak,fun seen ↦ no ⟨seen,order.before _ _⟩⟩,out⟩

theorem blocked_card (log : Timing.EntryLog t.dag t.log)
    (hit : Screen.Accept k i.val t) (pos : 0 < k) (once : TracePlan.SingleEntry t) :
    (blocked k t).card ≤ (authors i t).card + (silent i t).card := by
  rw [← blocked_eq log hit pos once,add_comm]
  exact card_le_card_sdiff_add_card

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation
