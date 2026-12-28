module

public import Proofs.BeeKEM.Security.VisibleRoute
public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

variable {U : Type} {g : DAG} {qs : List (Query U)} {s : View} {k : Nat}

open Classical in
noncomputable def rewriteQuery (qs : List (Query U)) : Query U → Query U
  | .compromise x v =>
      if ∃ i ∈ v, IsUpdate qs i then .compromise x v else .create x 0
  | r => r

noncomputable def project (t : Transcript U) : Transcript U :=
  {t with log := t.log.map (rewriteQuery t.log)}

theorem update (x : U) (i : Nat) :
    Query.update x i ∈ qs.map (rewriteQuery qs) ↔ Query.update x i ∈ qs := by
  refine ⟨fun h ↦ ?_,fun h ↦ List.mem_map.mpr ⟨_,h,rfl⟩⟩
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp h
  cases r <;> simp only [rewriteQuery] at eq <;> try contradiction
  · cases eq
    exact mem
  split at eq <;> contradiction

theorem challenge (x : U) (n i : Nat) :
    Query.challenge x n i ∈ qs.map (rewriteQuery qs) ↔ Query.challenge x n i ∈ qs := by
  refine ⟨fun h ↦ ?_,fun h ↦ List.mem_map.mpr ⟨_,h,rfl⟩⟩
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp h
  cases r <;> simp only [rewriteQuery] at eq <;> try contradiction
  · cases eq
    exact mem
  split at eq <;> contradiction

theorem compromise (x : U) :
    Query.compromise x s ∈ qs.map (rewriteQuery qs) ↔
      Query.compromise x s ∈ qs ∧ ∃ i ∈ s, IsUpdate qs i := by
  constructor
  · intro h
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp h
    cases r <;> simp only [rewriteQuery] at eq <;> try contradiction
    split at eq
    · cases eq
      exact ⟨mem,by assumption⟩
    contradiction
  rintro ⟨mem,up⟩
  exact List.mem_map.mpr ⟨_,mem,by rw [rewriteQuery,ite_eq_left up]⟩

theorem predicate : BeePred g k (qs.map (rewriteQuery qs)) ↔ BeePred g k qs := by
  refine ⟨Frontier.project (fun x i ↦ (update x i).symm)
    (fun x n i ↦ (challenge x n i).mpr) ?_,
    Frontier.project update (fun x n i ↦ (challenge x n i).mp)
      (fun x _ h _ ↦ ((compromise x).mp h).1)⟩
  rintro x v mem ⟨i,seen⟩
  exact (compromise x).mpr ⟨mem,i,ctou_seen seen⟩

theorem accept (t : Transcript U) (b : Bool) :
    Game.Accept k b (project t) ↔ Game.Accept k b t :=
  and_congr_left' predicate

theorem screen (t : Transcript U) (i : Nat) :
    Screen.Accept k i (project t) ↔ Screen.Accept k i t := by
  rw [Screen.Accept,accept,Screen.Accept]
  simp only [Screen.Marked,project,challenge,IsUpdate,update]

theorem same (t : Transcript U) : OperationTrace.Same (project t) t := by
  refine ⟨rfl,?_⟩
  have eq : Roster.item ∘ rewriteQuery t.log = Roster.item := by
    funext r
    cases r with
    | compromise => simp only [Function.comp_apply,rewriteQuery]; split <;> rfl
    | _ => rfl
  simp only [project,Roster.events,List.filterMap_map,eq]

theorem visible {m : Nat} (t : Transcript (User m)) : TracePlan.Visible (project t) := by
  intro x v yes
  obtain ⟨_,i,mem,u,up⟩ := (compromise x).mp yes
  exact ⟨i,mem,u,(update u i).mpr up⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
