module

public import Proofs.BeeKEM.PPT.Frontier.RangesClose
import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCollect

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Solo

open Live Live.Wide Live.Wide.Select Levels

theorem peers {M Q h k : Nat} {hh : 0 < h} {i : Live.Wide.Slot Q}
    {t : Transcript (Live.Wide.User M)} (single : M = 0)
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    TracePlan.LocalPeers i t ∧ TracePlan.InitialClear k i t ∧ (LeafChoice.exposed t).card ≤ 1 := by
  subst M
  have one (x y : User 0) : x = y := (Fin.eq_zero x).trans (Fin.eq_zero y).symm
  refine ⟨?_,?_,Finset.card_le_one.mpr fun x _ y _ ↦ one x y⟩
  · intro x j _ u _ ne
    exact (ne (one u x)).elim
  · rw [TracePlan.initial_clear_iff]
    intro x on
    have size : (TracePlan.roster i t).card ≤ 1 :=
      Finset.card_image_le.trans (TracePlan.members_le i t)
    have eq := Finset.card_le_one.mp size _ on _ (Subview.self_roster run hit.2.2)
    contradiction

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Solo
