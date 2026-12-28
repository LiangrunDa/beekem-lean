module

public import Proofs.BeeKEM.Security.VisibleRouteAffordable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Online TracePlan

theorem inherit_full {m q h k v : Nat} {p : 0 < h} {s t : Transcript (User m)} {i : Slot q}
    (same : OperationTrace.Same s t) (sub : Veil.Sub s.log t.log) (le : v ≤ k)
    (good : Cuts.Full p k i t) : Cuts.Full p v i s := by
  obtain ⟨ready,free⟩ := (TracePlan.full_iff p).mp good
  rw [Cuts.Full,TracePlan.full_iff p,same.feasible,same.required]
  refine ⟨ready,?_⟩
  intro x w leak
  obtain ⟨initial,rows⟩ := free x w (sub.compromise x w leak)
  have added : Scan.added s.log w x = Scan.added t.log w x := by
    ext j
    simp only [Scan.mem_added,← Roster.add_log,same.log]
  have events : Scan.personalEvents s.log w x = Scan.personalEvents t.log w x := by
    ext j
    simp only [Scan.mem_personalEvents,← Roster.add_log,same.log,same.update]
  have issued (j : Nat) : Scan.issuedAfter s.log w x j = Scan.issuedAfter t.log w x j := by
    rw [Scan.issuedAfter,Scan.issuedAfter,events]
  constructor
  · intro on
    rw [← Scan.after_adds] at initial
    rw [← Scan.after_adds,issued,Scan.lastAdd,added]
    exact le.trans (initial on)
  intro j on seen up
  rw [issued]
  exact le.trans (rows j on seen ((same.update x _).mp up))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
