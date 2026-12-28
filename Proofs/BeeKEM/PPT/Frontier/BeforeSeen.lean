module

public import Proofs.BeeKEM.PPT.Frontier.BeforeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before

open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {M Q h k : Nat} {hh : 0 < h} {t : Transcript (User M)} {x : User M} {s : View}

theorem no_update (run : Replay.RealLog Q hh k t) (leak : Query.compromise x s ∈ early t) :
    ¬ ∃ o ∈ s, IsUpdate t.log o := by
  obtain ⟨front,back,part⟩ := List.append_of_mem leak
  have split : t.log = front ++ Query.compromise x s :: (back ++ late t) := by
    calc
      t.log = early t ++ late t := List.takeWhile_append_dropWhile.symm
      _ = _ := by rw [part,List.append_assoc,List.cons_append]
  obtain ⟨cut,moment⟩ := RunBook.timeline run _ _ _ _ split
  have atLeak : Timing.AtLeak t.dag t.log x s front (back ++ late t) cut := ⟨moment,split⟩
  rintro ⟨o,seen,u,up⟩
  have pos := run.log.toActual.positive x s atLeak.leak o seen
  have before := (atLeak.sent_iff pos up).mpr (moment.inside o seen)
  have mem : Query.update u o ∈ early t := by rw [part]; exact List.mem_append_left _ before
  have impossible : quiet (Query.update u o) = true :=
    List.all_eq_true.mp List.all_takeWhile _ mem
  exact pos.ne' (of_decide_eq_true impossible)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before
