module

public import Proofs.BeeKEM.PPT.Frontier.BeaconLocal
public import Proofs.BeeKEM.PPT.Frontier.BeaconCounters

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Beacon

variable {M Q h k d : Nat} {t : Transcript (User M)} {hh : 0 < h} {i : Wide.Slot Q}

open Finset

open RunBook (jobs mem_keys gaps inside)
open RunBook.Repair (charge sum_keys key_iff no_sentinel)
open Turns (want bans)

theorem price_charge (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t = charge (users Q k t) (want hh i t) (bans k t) := by
  rw [price,← sum_keys (RunBook.roof_le run hit)]
  apply congrArg Finset.card
  ext ⟨u,l⟩
  rw [mem_keys,key_iff,users,mem_filter,and_iff_right (mem_univ _)]
  by_cases yes : (owed Q k t u).Nonempty
  · have gaps_eq : gaps (want hh i t u) (owed Q k t u) =
        gaps (want hh i t u) (bans k t u) := by
      unfold gaps
      congr 1
      ext n
      rw [inside,inside,mem_filter,mem_filter,owed,mem_filter,RunBook.forbidden_eq run]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,.inl h.2.1.ne'⟩,h.2⟩⟩
    rw [and_iff_right yes,jobs,jobs,no_sentinel (RunBook.roof_le run hit u),gaps_eq]
    rw [image_const yes,image_const (insert_nonempty _ _)]
  exact iff_of_false (fun job ↦ yes (RunBook.jobs_ne.mp ⟨_,job⟩)) fun both ↦ yes both.1

theorem price_history (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (full : Cuts.Full hh k i t) :
    price hh k i t ≤ (users Q k t).card + (RunBook.history (users Q k t) i t).card / (k+1) := by
  rw [price_charge run hit]
  exact RunBook.charge_history run hit full _

theorem price_window (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (full : Cuts.Full hh k i t) :
    price hh k i t ≤ (users Q k t).card + i.val / (k+1) := by
  rw [price_charge run hit]
  exact RunBook.charge_window run hit full _

theorem price_le (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (full : Cuts.Full hh k i t) : price hh k i t ≤ RunBook.price hh k i t := by
  rw [price_eq]
  exact RunBook.Restriction.price_le run hit _ full

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
