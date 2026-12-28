module

public import Proofs.BeeKEM.Security.CommonPackRotationRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open Live.Growing

variable {U : Type} {a x u : U} {xs us : List U} {jobs : List (Turn U)}
    {rs : List (Row U)} {i j e : Nat} {r z : Row U}

abbrev Here (rs : List (Row U)) (e i : Nat) (r : Row U) := (r,i) ∈ rs.zipIdx e

theorem Here.unique (h : Here rs e i r) (k : Here rs e i z) : r = z :=
  (List.mem_zipIdx h).2.2.trans (List.mem_zipIdx k).2.2.symm

theorem Here.bounds (h : Here rs e i r) : e ≤ i ∧ i < e+rs.length :=
  ⟨(List.mem_zipIdx h).1,(List.mem_zipIdx h).2.1⟩

theorem Here.prepend (h : Here rs (e+j) i r) (pre : List (Row U)) (len : pre.length = j) :
    Here (pre ++ rs) e i r := by
  rw [Here,List.zipIdx_append,len]
  exact List.mem_append_right _ h

theorem Here.append (h : Here rs e i r) (after : List (Row U)) :
    Here (rs ++ after) e i r := by
  rw [Here,List.zipIdx_append]
  exact List.mem_append_left _ h

variable [DecidableEq U] {s : View} {count : U → Nat} {msg : Query U}

theorem history_occurs (hit : msg ∈ history us count e rs) :
    ∃ r i, Here rs e i r ∧ ∃ c, msg ∈ r.log us c i := by
  induction rs generalizing e count with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_append.mp hit with left | right
    · exact ⟨r,e,List.mem_cons_self,count,left⟩
    obtain ⟨z,i,inside,rest⟩ := ih right
    exact ⟨z,i,List.mem_cons_of_mem _ inside,rest⟩

theorem Here.contains (h : Here rs e i r) (us : List U) (count : U → Nat) :
    ∃ c, r.log us c i ⊆ history us count e rs := by
  induction rs generalizing e count with
  | nil => contradiction
  | cons z rs ih =>
    rcases List.mem_cons.mp h with same | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ⟨count,List.subset_append_left _ _⟩
    obtain ⟨c,ok⟩ := ih later (z.bump count)
    exact ⟨c,ok.trans (List.subset_append_right _ _)⟩

theorem in_row (r : Row U) (e : Nat) (count : U → Nat) (us : List U) :
    msg ∈ r.log us count e ↔
      msg = .update r.author e ∨
      (r.asked = true ∧ msg = .challenge r.author (count r.author+1) e) ∨
      (r.leaked = true ∧ msg = .compromise r.author (past e)) ∨
      ∃ x ∈ us.erase r.author, msg = .deliver r.author (count r.author+1) x := by
  cases h : r.asked <;> cases l : r.leaked <;>
    simp [Row.log,h,l,receipt,deliveries,eq_comm] <;> tauto

omit [DecidableEq U] in
theorem in_prefix (hit : msg ∈ invitations a xs) :
    msg = .create a 0 ∨ (∃ u i, msg = .add a u i ∧ i ≤ xs.length) ∨
      ∃ c u, msg = .deliver a c u := by
  induction xs with
  | nil => exact .inl (List.mem_singleton.mp hit)
  | cons y ys ih =>
    rcases List.mem_append.mp hit with early | late
    · rcases ih early with cr | ⟨b,j,eq,hi⟩ | sent
      · exact .inl cr
      · exact .inr (.inl ⟨b,j,eq,Nat.le_succ_of_le hi⟩)
      exact .inr (.inr sent)
    rcases List.mem_cons.mp late with rfl | delivery
    · exact .inr (.inl ⟨_,_,rfl,le_rfl⟩)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp delivery
    exact .inr (.inr ⟨_,_,rfl⟩)

theorem classify (hit : msg ∈ trace a xs jobs) (no : msg ∉ invitations a xs) :
    ∃ r i, Here (rows a jobs) (xs.length+1) i r ∧
      ∃ c, msg ∈ r.log (a :: xs) c i :=
  history_occurs ((List.mem_append.mp hit).resolve_left no)

theorem invite_bound (hit : Query.add u x i ∈ trace a xs jobs) : i ≤ xs.length := by
  rcases List.mem_append.mp hit with early | post
  · have both : u = a ∧ i ≤ xs.length := by simpa using in_prefix early
    exact both.2
  obtain ⟨r,j,_,c,inside⟩ := history_occurs post
  simp [in_row] at inside

theorem updated (hit : Query.update u i ∈ trace a xs jobs) :
    ∃ r, Here (rows a jobs) (xs.length+1) i r ∧ u = r.author := by
  have no : Query.update u i ∉ invitations a xs := fun h ↦ by simpa using in_prefix h
  obtain ⟨r,j,mem,c,inside⟩ := classify hit no
  simp only [in_row,Query.update.injEq,reduceCtorEq,and_false,exists_false,or_false] at inside
  exact ⟨r,inside.2.symm ▸ mem,inside.1⟩

theorem challenged {c : Nat} (hit : Query.challenge u c i ∈ trace a xs jobs) :
    ∃ r, Here (rows a jobs) (xs.length+1) i r ∧ r.asked = true := by
  have no : Query.challenge u c i ∉ invitations a xs := fun h ↦ by simpa using in_prefix h
  obtain ⟨r,j,mem,v,inside⟩ := classify hit no
  simp only [in_row,Query.challenge.injEq,reduceCtorEq,and_false,exists_false,or_false,
    false_or] at inside
  exact ⟨r,inside.2.2.2.symm ▸ mem,inside.1⟩

theorem compromised (hit : Query.compromise u s ∈ trace a xs jobs) :
    ∃ i, Here (rows a jobs) (xs.length+1) i ⟨u,.restore⟩ ∧ s = past i := by
  have no : Query.compromise u s ∉ invitations a xs := fun h ↦ by simpa using in_prefix h
  obtain ⟨⟨y,d⟩,j,mem,c,inside⟩ := classify hit no
  simp only [in_row,Query.compromise.injEq,reduceCtorEq,and_false,exists_false,or_false,
    false_or,Row.leaked,decide_eq_true_eq] at inside
  obtain ⟨rfl,rfl,eq⟩ := inside
  exact ⟨j,mem,eq⟩

theorem Here.update (h : Here (rows a jobs) (xs.length+1) i r) :
    Query.update r.author i ∈ trace a xs jobs := by
  obtain ⟨c,sub⟩ := h.contains (a :: xs) (initial a xs.length)
  exact List.mem_append_right _ (sub ((in_row ..).mpr (.inl rfl)))

theorem Here.challenge (h : Here (rows a jobs) (xs.length+1) i r) (yes : r.asked = true) :
    ∃ c, Query.challenge r.author c i ∈ trace a xs jobs := by
  obtain ⟨c,sub⟩ := h.contains (a :: xs) (initial a xs.length)
  exact ⟨_,List.mem_append_right _ (sub ((in_row ..).mpr (.inr (.inl ⟨yes,rfl⟩))))⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
