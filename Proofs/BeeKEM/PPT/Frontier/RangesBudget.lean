module

public import Proofs.BeeKEM.PPT.Frontier.RangesBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges

open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {M Q h k : Nat} {hh : 0 < h} {t : Transcript (User M)} {i : Wide.Slot Q}

theorem price_min (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (full : Cuts.Full hh k i t) :
    RunBook.price hh k i t ≤ min (Exposure.reports t).card
      ((LeafChoice.exposed t).card + i.val / (k+1)) :=
  le_min (RunBook.price_snapshots full run) (RunBook.price_window run hit full)

theorem price_reports
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) (full : Cuts.Full hh k i t) :
    RunBook.price hh k i t ≤ (Exposure.reports t).card :=
  (price_min run hit full).trans (min_le_left _ _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges
