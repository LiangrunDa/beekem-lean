module

public import Proofs.BeeKEM.Security.FrontierRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

open Finset Online TracePlan

theorem old_subset {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}
    {P : Suite} {v : BeeKEM.Sample (User m) P} {R : View}
    (run : Replay.RealLog q p k t) (up : IsUpdate t.log (i.val+1))
    (log : Roster.Aligned v t.dag t.log) (ok : Published v R) :
    ∀ j ∈ Cuts.old p i t, j.val+1 ∈ R := by
  intro j hj
  obtain ⟨ne,on⟩ := mem_erase.mp hj
  have covered : Sum.inr j ∈ Subview.scope i t :=
    Subview.scope_cover run up (mem_erase.mpr ⟨fun eq ↦ ne (Sum.inr.inj eq),mem_toRight.mp on⟩)
  obtain ⟨l,path,other⟩ := Subview.scope_iff.mp covered
  obtain ⟨_,change⟩ := Subview.visit_update run up (Subview.visit_iff.mpr path)
  obtain ⟨different,row⟩ := mem_erase.mp other
  obtain ⟨⟨x,sent⟩,latest⟩ := row_recent.mp (run.roster_recent change row)
  have last := latest x sent
  obtain ⟨b,posted⟩ := change
  obtain ⟨seen,_,op⟩ := update_of_log log (Nat.succ_pos _) posted
  have distinct : x ≠ b := by
    rintro rfl
    exact different ((last_row sent last).symm.trans
      (last_row posted (Archive.LastRotation.self ..)))
  apply ok _ seen x (by simpa only [op,Action.author] using distinct)
  refine ⟨by rw [log.graph]; exact last.1,(update_of_log log (Nat.succ_pos _) sent).2,?_⟩
  intro e he τ act
  have mem := v.net.dag.event_subset v.closed seen he
  rw [log.graph] at he
  apply last.2 e he
  exact Roster.update_log.mp ((log.records e (log.positive e mem) _).mpr
    ⟨mem,by rw [act]; rfl⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay
