module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyGround
public import Proofs.BeeKEM.Security.PhaseRenewBranchRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide Wide.Select Wide.Select.Common.Pack

variable {m q : Nat} {s j : Wide.Slot q} {t v : Transcript (User m)} {b : User m}

theorem Ground.range (h : Ground t) (up : IsUpdate t.log (s.val+1))
    {e : Nat} (mem : e ∈ t.dag.atEvent (s.val+1)) : 0 < e ∧ e ≤ s.val+1 := by
  rcases Finset.mem_insert.mp mem with rfl | old
  · exact ⟨Nat.succ_pos _, le_rfl⟩
  · exact ⟨h.positive _ (Nat.succ_pos _) up e old,(t.dag.ranked old).le⟩

theorem Ground.event (h : Ground t) (up : IsUpdate t.log (s.val+1))
    {e : Nat} (lo : 0 < e) (hi : e ≤ s.val+1) :
    Roster.eventAt t.log e = Roster.eventAt (throughRow s t.log) e := by
  obtain ⟨a,hit⟩ := up
  obtain ⟨rest,split⟩ := through_prefix s t.log
  have serial : Serial 1 (throughRow s t.log ++ rest) := split.symm ▸ h.serial
  have mem : Query.update a (s.val+1) ∈ throughRow s t.log :=
    (h.serial.through_update _).mpr ⟨hit,le_rfl⟩
  exact (congrArg (fun log ↦ Roster.eventAt log e) split.symm).trans
    (Renew.BranchRule.event_prefix serial mem lo hi)

namespace EqualAt

open Roster

variable (h : EqualAt t v s) (l : Ground t) (r : Ground v)

include h l r

theorem update (hit : Query.update b (s.val+1) ∈ t.log) :
    Query.update b (s.val+1) ∈ v.log :=
  (h.issued_iff l.serial r.serial (r := .update b (s.val+1)) (Nat.succ_pos _) le_rfl).mp hit

theorem published (up : IsUpdate t.log (s.val+1)) : IsUpdate v.log (s.val+1) :=
  up.imp fun _ hit ↦ h.update l r hit

theorem event (up : IsUpdate t.log (s.val+1)) {e : Nat}
    (mem : e ∈ t.dag.atEvent (s.val+1)) : eventAt t.log e = eventAt v.log e := by
  obtain ⟨lo,hi⟩ := l.range up mem
  rw [l.event up lo hi,r.event (h.published l r up) lo hi,h.log]

theorem labels (up : IsUpdate t.log (s.val+1)) :
    stamp t.dag t.log (s.val+1) = stamp v.dag v.log (s.val+1) := by
  have prior := h.graph (s.val+1) (Nat.succ_pos _) le_rfl
  have eq : t.dag.atEvent (s.val+1) = v.dag.atEvent (s.val+1) := by
    rw [DAG.atEvent,DAG.atEvent,prior]
  have root : creator t.dag t.log (s.val+1) = creator v.dag v.log (s.val+1) := by
    have same : Roster.first t.dag (s.val+1) = Roster.first v.dag (s.val+1) :=
      le_antisymm (Finset.min'_le _ _ (eq.symm ▸ Roster.first_mem v.dag _))
        (Finset.min'_le _ _ (eq ▸ Roster.first_mem t.dag _))
    rw [creator,creator,h.event l r up (Roster.first_mem ..),same]
  have replay := Renew.BranchRule.replay_eq (s := t.dag.past (s.val+1)) root
    (fun e old ↦ h.graph e (l.positive _ (Nat.succ_pos _) up _ old) (t.dag.ranked old).le)
    (fun _ old ↦ h.event l r up (Finset.mem_insert_of_mem old))
  rw [stamp,stamp,replay,prior]

theorem source (up : IsUpdate t.log (s.val+1)) (b : User m) :
    Roster.source t.dag t.log (s.val+1) b = Roster.source v.dag v.log (s.val+1) b := by
  rw [Roster.source,Roster.source,← h.labels l r up]
  cases tag : stamp t.dag t.log (s.val+1) b with
  | none => rfl
  | some idx =>
    cases idx with
    | zero => rfl
    | succ j =>
      have old := l.prior _ (Nat.succ_pos _) up _ _ tag
      simp only [Option.map_some,Roster.entry,h.event l r up (Finset.mem_insert_of_mem old)]

theorem initial (need : RosterInitial t.dag t.log s b) : RosterInitial v.dag v.log s b := by
  obtain ⟨⟨u,hit,ne,_⟩,src⟩ := need
  have tag := (h.source l r ⟨_,hit⟩ b).symm.trans src
  have up := h.update l r hit
  exact ⟨⟨u,up,ne,r.cold _ (Nat.succ_pos _) ⟨_,up⟩ b tag⟩,tag⟩

theorem row (edge : RosterRow t.dag t.log s j) : RosterRow v.dag v.log s j := by
  obtain ⟨a,b,hit,ne,prior,rot,last,src⟩ := edge
  have same := h.graph (s.val+1) (Nat.succ_pos _) le_rfl
  have view : t.dag.atEvent (s.val+1) = v.dag.atEvent (s.val+1) := by
    rw [DAG.atEvent,DAG.atEvent,same]
  have earlier : j.val+1 ≤ s.val+1 := (t.dag.ranked prior).le
  refine ⟨a,b,h.update l r hit,ne,same ▸ prior,
    (h.issued_iff l.serial r.serial (r := .update b (j.val+1)) (Nat.succ_pos _) earlier).mp rot,
    ⟨view ▸ last.1,?_⟩,(h.source l r ⟨_,hit⟩ b).symm.trans src⟩
  intro i mem up
  rw [← view] at mem
  obtain ⟨lo,hi⟩ := l.range (s := s) ⟨_,hit⟩ mem
  exact last.2 i mem ((h.issued_iff l.serial r.serial (r := .update b i) lo hi).mpr up)

end EqualAt

end Proofs.BeeKEM.Security.Live.Phase.Learning
