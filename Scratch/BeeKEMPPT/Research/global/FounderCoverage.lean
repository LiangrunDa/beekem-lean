import Proofs.BeeKEM.Security.SelectLevelsNamesRegular
import Proofs.BeeKEM.PPT.Frontier.BeaconFinal

namespace Proofs.BeeKEM.Security.OneUpdate
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Online
open PPT.Frontier.Fields

variable {m q h k : Nat} {i : Wide.Slot q} {t : Transcript (User m)} {hh : 0 < h}

theorem founder_full (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (pos : 0 < k)
    (once : TracePlan.SingleEntry t) (clean : TracePlan.NoDeletion i t)
    (early : ∀ b s, Query.compromise b s ∈ t.log → ¬ ∃ o ∈ s, IsUpdate t.log o) :
    Cuts.Full hh k i t ↔ ∀ b s, Query.compromise b s ∈ t.log → b ∉ Names.untouched i t := by
  have reg : TracePlan.Regular i t := ⟨once, clean.ordered⟩
  have mem (b : User m) : Sum.inl b ∈ TracePlan.roster i t ↔ b ∈ Names.untouched i t := by
    rw [← run.current hit reg, TracePlan.mem_chosen]
    exact Names.initial_iff run hit reg
  rw [Cuts.Full,run.full hit reg pos]
  constructor
  · exact fun safe b s leak active ↦ safe ⟨b,s,leak,(mem b).mpr active,early b s leak⟩
  · rintro apart ⟨b,s,leak,active,_⟩
    exact apart b s leak ((mem b).mp active)

theorem founder_late (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (pos : 0 < k)
    (once : TracePlan.SingleEntry t) (clean : TracePlan.NoDeletion i t)
    (opening : ∀ b s, Query.compromise b s ∈ t.log → s = ∅)
    (done : Before.later t = 0)
    (apart : ∀ b s, Query.compromise b s ∈ t.log → b ∉ TracePlan.members i t) :
    Cuts.Full hh k i t ∧ Before.later t ≤ 0 := by
  refine ⟨(founder_full run hit pos once clean ?_).mpr ?_,done.le⟩
  · intro b s leak
    rw [opening b s leak]
    simp
  exact fun b s leak active ↦ apart b s leak (Finset.mem_sdiff.mp active).1

end Proofs.BeeKEM.Security.OneUpdate
