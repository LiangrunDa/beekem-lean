module

public import Proofs.BeeKEM.PPT.Frontier.BeaconFees
public import Proofs.BeeKEM.PPT.Frontier.BeaconCover

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset

variable {M Q h k : Nat} {t : Transcript (User M)} {hh : 0 < h} {i : Wide.Slot Q}

theorem price_counters (full : Cuts.Full hh k i t) (run : Replay.RealLog Q hh k t) :
    price hh k i t ≤ (counters t).card := by
  rw [price_eq]
  refine (RunBook.Restriction.price_counters _ full run).trans (card_le_card (image_mono _ ?_))
  rintro ⟨b,s⟩ mem
  obtain ⟨leak,r,hr⟩ := RunBook.Restriction.mem_reports.mp mem
  obtain ⟨bad,on⟩ := mem_inter.mp hr
  rw [List.mem_toFinset,Scan.mem_leaks]
  have cut : t.log = Before.early t ++ Before.late t := List.takeWhile_append_dropWhile.symm
  rw [cut,List.mem_append] at leak
  rcases leak with early | later
  · exfalso
    rcases Turns.mem_demand.mp on with ⟨allow,_⟩ | ⟨j,_,rot,rfl⟩
    · exact (free_iff t b).mp allow ⟨s,early⟩
    have pos := Turns.pos_at rot
    have le := (mem_Ioc.mp ((Turns.positive_segment pos).mp bad)).2
    rw [Turns.zero_of_blind (Before.no_update run early)] at le
    exact pos.not_ge le
  exact later

theorem counters_later (t : Transcript (User M)) : (counters t).card ≤ Before.later t := by
  refine card_image_le.trans ((List.toFinset_card_le _).trans_eq ?_)
  rw [Scan.leaks,List.length_filterMap_eq_countP,Before.later]
  exact List.countP_congr fun e _ ↦ by cases e <;> rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
