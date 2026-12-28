module

public import Proofs.BeeKEM.Security.GeneralRosterLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} {P : Suite} {g : DAG} {qs : List (Query U)}
  {N : Network U P} {s b : View} {i j : Nat} {x : U} {z : Tags U} {t : Tree U P}

def authors (N : Network U P) (s : View) (z : Tags U) : View :=
  s.filter fun i ↦ (match N.msg i with
    | .update a _ _ => decide (z a = some (i+1))
    | _ => false) = true

theorem authors_subset : authors N s z ⊆ s := Finset.filter_subset ..

theorem mem_authors (rot : (N.msg i).Rotates x) :
    i ∈ authors N s z ↔ i ∈ s ∧ z x = some (i+1) := by
  rw [authors, Finset.mem_filter]
  cases msg : N.msg i <;> simp [msg, Message.Rotates] at rot
  subst x
  simp

theorem last_iff : LastUpdate N (authors N s z) x i ↔
    i ∈ s ∧ (N.msg i).Rotates x ∧ z x = some (i+1) := by
  constructor
  · rintro ⟨mem, rot, _⟩
    exact ⟨authors_subset mem, rot, ((mem_authors rot).mp mem).2⟩
  · rintro ⟨mem, rot, label⟩
    refine ⟨(mem_authors rot).mpr ⟨mem, label⟩, rot, ?_⟩
    intro j hj turn
    have same := Option.some.inj (((mem_authors turn).mp hj).2.symm.trans label)
    exact (Nat.succ.inj same).le

variable [DecidableEq U] {y : Sample U P}

theorem relabel (cur : CurrentVersions N s t)
    (f : ∀ a, t.key a ≠ none → ∀ i, LastUpdate N s a i → LastUpdate N b a i) :
    CurrentVersions N b t := by
  induction t with
  | node l r vs il ir =>
    refine ⟨il cur.1 (fun a live ↦ f a fun miss ↦ live (Tree.none_children miss).1),
      ir cur.2.1 (fun a live ↦ f a fun miss ↦ live (Tree.none_children miss).2), ?_⟩
    intro v eq
    obtain ⟨a, live, i, last, used⟩ := cur.2.2 v eq
    exact ⟨a, live, i, f a live i last, used⟩
  | _ => trivial

theorem Aligned.advance (log : Aligned y g qs) (hi : i ∈ y.seen)
    (earlier : ∀ e ∈ s, e < i)
    (post : Tied y.net (insert i s) (push qs z i) t)
    (live : t.key x ≠ none)
    (last : LastUpdate y.net (insert i (authors y.net s z)) x j) :
    LastUpdate y.net (authors y.net (insert i s) (push qs z i)) x j := by
  have active := mt (post.none_iff x).mp live
  apply last_iff.mpr
  rcases Finset.mem_insert.mp last.1 with rfl | old
  · obtain ⟨idx, value⟩ := Option.ne_none_iff_exists'.mp active
    refine ⟨Finset.mem_insert_self .., last.2.1, ?_⟩
    rcases log.step hi value with same | ⟨_, norot⟩
    · exact value.trans (congrArg some same)
    · exact (norot last.2.1).elim
  · obtain ⟨mem, label⟩ := (mem_authors last.2.1).mp old
    have norot : ¬ (y.net.msg i).Rotates x := fun rot ↦
      (earlier j mem).not_ge (last.2.2 i (Finset.mem_insert_self ..) rot)
    exact ⟨Finset.mem_insert_of_mem mem, last.2.1, log.retain hi label norot active⟩

theorem Aligned.keep (log : Aligned y g qs) (hi : i ∈ y.seen)
    (earlier : ∀ e ∈ s, e < i) (post : Tied y.net (insert i s) (push qs z i) t)
    (cur : CurrentVersions y.net (insert i (authors y.net s z)) t) :
    CurrentVersions y.net (authors y.net (insert i s) (push qs z i)) t :=
  relabel cur (fun _ live _ ↦ log.advance hi earlier post live)

end Proofs.BeeKEM.Security.Live.Roster
