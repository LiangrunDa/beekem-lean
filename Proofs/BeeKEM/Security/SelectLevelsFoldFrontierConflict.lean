module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierChanges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset TracePlan Online
open Participation (blind mem_blind)

variable {m q h k : Nat} {p : 0 < h} {i : Slot q}
    {s : View} {t : Transcript (User m)} {M : Mask m q}

open Accounting

variable {P : Suite} {v : BeeKEM.Sample (User m) P} {d j l : Nat} {a b : User m}

def laterInvite (t : Transcript (User m)) : Prop :=
  ∃ (b a : User m) (j l : Nat), 0 < j ∧ j < l ∧
    Query.update b j ∈ t.log ∧ Query.add a b l ∈ t.log

def extra (d : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  3 ≤ (edits t).card ∧ 5 + t.log.countP readOnly ≤ q ∧ 7 ≤ q ∧
    (¬ SeesPeers i t ∨ laterInvite t ∨ d+1 < (members i t).card)

theorem again (run : Replay.RealLog q p k t) (up : IsUpdate t.log (i.val+1))
    (bad : laterInvite t) : 3 ≤ (edits t).card := by
  obtain ⟨b,a,j,l,pos,lt,rot,add⟩ := bad
  obtain ⟨_,w,log,auth,_⟩ := sample run up
  obtain ⟨hj,τ,sent⟩ := update_of_log log pos rot
  have hl := ((log.records _ (pos.trans lt) _).mp (Roster.add_log.mpr add)).1
  rw [edits_eq log]
  exact return_cost (Subset.refl _) w.closed auth hj hl lt sent ((log.add_iff hl).mp ⟨_,add⟩)

variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
include run hit

theorem invite (bad : Renewal.Discrepancy k i t) : laterInvite t := by
  obtain ⟨b,_,v,leak,_,_,lag|excess⟩ := bad
  · have pos := run.log.toActual.event (Nat.succ_pos _) hit.2.2
    obtain ⟨j,hj,up,_,l,_,lt,_,add⟩ := (Renewal.missing_pair run pos).mp lag.1
    exact ⟨b,_,j,l,pos.pos _ hj,lt,up,add⟩
  have pos := run.log.toActual.snapshot leak
  obtain ⟨j,hj,up,_,l,_,lt,_,add⟩ := (Renewal.missing_pair run pos).mp excess.missing
  exact ⟨b,_,j,l,pos.pos _ hj,lt,up,add⟩

theorem denied (pos : 0 < k) (bad : ¬ Cuts.Full p k i t) (seen : ¬ Unseen i t) :
    extra d i t := by
  have clash : ∃ a, a ∈ chosen (required p i t) ∧ a ∈ Exposure.revealed q k t := by
    rw [Cuts.Full,TracePlan.full_iff p,and_iff_right (run.ready hit),SharedRows.free_iff] at bad
    exact not_disjoint_iff.mp bad
  obtain ⟨a,conflict⟩ := clash
  have least : 5 + t.log.countP readOnly ≤ q := by
    by_contra! low
    obtain ⟨b,_,on,s,leak,dark⟩ := (blind_iff run hit pos low a).mp conflict
    exact seen ⟨b,s,leak,on,dark⟩
  obtain ⟨_,_,leak,_⟩ := Exposure.mem_revealed.mp conflict.2
  obtain ⟨_,_,ask⟩ := hit.2.1
  have lower := two ask leak
  by_cases vis : SeesPeers i t
  · have no : ¬ InitialClear k i t := fun ok ↦ bad ((run.peer_full hit vis).mpr ok)
    have back := invite run hit (((Renewal.initial_iff run pos hit).mp no).resolve_left seen)
    exact ⟨again run hit.2.2 back,least,by omega,.inr (.inl back)⟩
  exact ⟨missed_changes run hit.2.2 vis,least,by omega,.inl vis⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
