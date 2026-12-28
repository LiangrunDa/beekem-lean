module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

variable {U : Type} {g : DAG} {qs rs : List (Query U)} {s : View} {k : Nat}

theorem empty_iff :
    ctou g qs s = ∅ ↔ ¬ ∃ o ∈ s, IsUpdate qs o := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro none ⟨o,seen,up⟩
    obtain ⟨j,mem,_⟩ := ctou_covers (g := g) seen up
    exact none j mem
  exact fun none o mem ↦ none ⟨o,ctou_seen mem⟩

theorem project (upd : ∀ x i, Query.update x i ∈ qs ↔ Query.update x i ∈ rs)
    (ask : ∀ x n i, Query.challenge x n i ∈ qs → Query.challenge x n i ∈ rs)
    (leak : ∀ x s, Query.compromise x s ∈ qs → (ctou g qs s).Nonempty →
      Query.compromise x s ∈ rs)
    (safe : BeePred g k rs) : BeePred g k qs := by
  intro x n i hc y v hs o ho
  have seen : o ∈ ctou g rs v := by
    simpa only [ctou,Set.mem_ofPred_eq,LatestAt,IsUpdate,upd] using ho
  have chain {f : Fin k → Nat} (ok : UpdateChain g rs y f) : UpdateChain g qs y f :=
    ⟨fun j ↦ (upd y _).mpr (ok.present j),ok.ordered⟩
  rcases safe x n i (ask x n i hc) y v (leak y v hs ⟨o,ho⟩) o seen with
    ⟨pos,f,t,h⟩ | ⟨r,t,h⟩ | ⟨pos,f,t,h⟩
  · exact .inl ⟨pos,f,chain t,h⟩
  · exact .inr (.inl ⟨r,(upd y _).mpr t,h⟩)
  · exact .inr (.inr ⟨pos,f,chain t,h⟩)

open Classical in
noncomputable def keep (g : DAG) (qs : List (Query U)) : Query U → Bool
  | .compromise _ v => decide (ctou g qs v).Nonempty
  | _ => true

noncomputable def prune (g : DAG) (qs : List (Query U)) :=
  qs.filter (keep g qs)

theorem update (x : U) (i : Nat) :
    Query.update x i ∈ prune g qs ↔ Query.update x i ∈ qs := by
  simp [prune,keep]

theorem challenge (x : U) (n i : Nat) :
    Query.challenge x n i ∈ prune g qs ↔ Query.challenge x n i ∈ qs := by
  simp [prune,keep]

theorem compromise (x : U) :
    Query.compromise x s ∈ prune g qs ↔
      Query.compromise x s ∈ qs ∧ (ctou g qs s).Nonempty := by
  simp [prune,keep]

theorem predicate : BeePred g k (prune g qs) ↔ BeePred g k qs := by
  exact ⟨project (fun x i ↦ (update x i).symm) (fun x n i ↦ (challenge x n i).mpr)
    (fun x _ yes mem ↦ (compromise x).mpr ⟨yes,mem⟩),
    project update (fun x n i ↦ (challenge x n i).mp)
      (fun x _ yes _ ↦ ((compromise x).mp yes).1)⟩

noncomputable def scoreLog (t : Transcript U) : Transcript U :=
  {t with log := prune t.dag t.log}

theorem accept (t : Transcript U) (guess : Bool) :
    Game.Accept k guess (scoreLog t) ↔ Game.Accept k guess t :=
  and_congr_left' predicate

theorem screen (t : Transcript U) (i : Nat) :
    Screen.Accept k i (scoreLog t) ↔ Screen.Accept k i t := by
  rw [Screen.Accept,accept,Screen.Accept]
  simp only [Screen.Marked,scoreLog,challenge,IsUpdate,update]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
