module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesPlayer
public import Proofs.BeeKEM.Security.PhaseRenewBranchRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open Timing Renew

def Step (c : Nat) (pre : List (Query (User m))) (post : List (Query (User m))) :
    Query (User m) → Prop
  | .compromise x _ => Checkpoint pre c ∧
      ∃ e j tail, 0 < e ∧ post = .update x e :: .challenge x j e :: tail
  | .challenge x _ e => ∃ before, pre = before ++ [.update x e] ∧
      (e = c ∨ ∃ left s, before = left ++ [.compromise x s])
  | _ => True

def Linked (c : Nat) (pre log : List (Query (User m))) : Prop :=
  ∀ left z right, log = left ++ z :: right → Step c (pre ++ left) right z

theorem linked_cons {z : Query (User m)} :
    Linked c pre (z :: qs) ↔ Step c pre qs z ∧ Linked c (pre ++ [z]) qs := by
  constructor
  · intro ok
    refine ⟨by simpa using ok [] z qs rfl,?_⟩
    intro left r right eq
    simpa using ok (z::left) r right (congrArg (z :: ·) eq)
  rintro ⟨head,tail⟩ left r right eq
  cases left with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    simpa using head
  | cons w left =>
    obtain ⟨rfl,more⟩ := List.cons.inj eq
    simpa using tail _ _ _ more

theorem linked_skip (quiet : ∀ z ∈ qs, ∀ left right, Step c left right z)
    (done : Linked c (pre ++ qs) post) : Linked c pre (qs ++ post) := by
  induction qs generalizing pre with
  | nil => simpa using done
  | cons z zs ih =>
    rw [List.cons_append,linked_cons]
    exact ⟨quiet z List.mem_cons_self _ _,ih
      (fun _ mem ↦ quiet _ (List.mem_cons_of_mem _ mem)) (by simpa using done)⟩

theorem linked_rows (valid : ∀ t ∈ rows, t.Valid g c r)
    (point : Checkpoint pre c) : Linked c pre (records r rows) := by
  induction rows generalizing pre with
  | nil => intro left r right eq; simp [records] at eq
  | cons t ts ih =>
    have pos := (valid t List.mem_cons_self).late
    change Linked c pre (t.entries r ++ records r ts)
    rw [Row.entries,List.append_assoc]
    apply linked_skip
    · intro z mem left right
      obtain ⟨_,_,rfl⟩ := turns_only _ _ _ mem
      trivial
    simp only [List.cons_append,List.nil_append,linked_cons]
    refine ⟨⟨BranchRule.checkpoint point,_,_,_,by omega,rfl⟩,True.intro,
      ⟨_,rfl,.inr ⟨_,_,rfl⟩⟩,ih (fun z hz ↦ valid z (List.mem_cons_of_mem _ hz)) ?_⟩
    exact BranchRule.checkpoint (BranchRule.checkpoint (BranchRule.checkpoint
      (BranchRule.checkpoint point)))

theorem linked (good : (a :: b :: xs).Nodup)
    (valid : ∀ t ∈ rows, t.Valid g (base xs) r) :
    Linked (base xs) [] (history a b xs r rows) := by
  simp only [history,startLog,List.append_assoc]
  apply linked_skip
  · intro z mem left right
    have shape := early good _ mem
    cases z <;> first | contradiction | trivial
  simp only [receipt,List.cons_append,List.nil_append,linked_cons]
  refine ⟨True.intro,⟨_,rfl,.inl rfl⟩,?_⟩
  apply linked_skip
  · intro z mem left right
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    trivial
  apply linked_rows valid
  apply BranchRule.checkpoint
  exact ⟨⟨a,base xs + 1,by simp⟩,by unfold base; omega,⟨a,by simp⟩⟩

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
