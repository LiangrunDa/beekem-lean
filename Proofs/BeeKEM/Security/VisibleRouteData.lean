module

public import Proofs.BeeKEM.Security.VisibleRouteLog
public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open TracePlan

variable {m q : Nat} (t : Transcript (User m))

theorem project_edits : Frontier.edits (project t) = Frontier.edits t := by
  simp only [Frontier.edits,Frontier.issuedOps,Accounting.changesAt,Accounting.invitations,
    Accounting.removals,joins,leaves,Roster.eventAt,(same t).log]
  rfl

theorem project_audience : Frontier.audience (project t) = Frontier.audience t := by
  ext x
  rw [Frontier.mem_audience,Frontier.mem_audience]
  refine ⟨?_,fun ⟨a,c,h⟩ ↦ ⟨a,c,List.mem_map.mpr ⟨_,h,rfl⟩⟩⟩
  rintro ⟨a,c,h⟩
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp h
  cases r <;> simp only [rewriteQuery] at eq <;> try contradiction
  · split at eq <;> contradiction
  cases eq
  exact ⟨_,_,mem⟩

theorem project_deliveries :
    (project t).log.countP Frontier.delivery = t.log.countP Frontier.delivery := by
  have eq : Frontier.delivery ∘ rewriteQuery t.log = Frontier.delivery := by
    funext r
    cases r with
    | compromise => simp only [Function.comp_apply,rewriteQuery]; split <;> rfl
    | _ => rfl
  rw [project,List.countP_map,eq]

theorem project_invite : Frontier.laterInvite (project t) ↔ Frontier.laterInvite t := by
  simp only [Frontier.laterInvite,(same t).update,← Roster.add_log,(same t).log]

theorem project_peers (i : Slot q) : LocalPeers i (project t) ↔ LocalPeers i t := by
  have event (j : Nat) : Roster.eventAt (project t).log j = Roster.eventAt t.log j := by
    rw [Roster.eventAt,Roster.eventAt,(same t).log]
  have active (j : Nat) : Roster.active t.dag (project t).log j =
      Roster.active t.dag t.log j :=
    Phase.Renew.BranchRule.active_eq (fun _ _ ↦ rfl) (fun a _ ↦ event a)
  simp only [LocalPeers,SeesMember,affects,changed,joins,leaves,event,active,(same t).dag]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
