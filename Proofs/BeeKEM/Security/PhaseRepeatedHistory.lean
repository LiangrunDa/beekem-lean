module

public import Proofs.BeeKEM.Security.PhaseRepeatedMarkers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}
variable {d i p c f : Nat} {rs : List Nat} {x : U} {s v : View}

def Shape (a : U) : Query U → Prop
  | .update x _ => x = a
  | .add .. => False
  | _ => True

theorem timeline_shape {y : Query U} (mem : y ∈ timeline a d s rs) : Shape a y := by
  induction rs generalizing d s with
  | nil => contradiction
  | cons l ls ih =>
    rw [timeline,List.mem_append] at mem
    rcases mem with head | tail
    · simp only [blockLog,List.mem_append,receipt,List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with (rot | rfl) | rfl | rfl
      · obtain ⟨_,_,rfl⟩ := turns_only _ _ _ rot
        exact rfl
      · trivial
      · exact rfl
      · trivial
    · exact ih tail

theorem first_solo (good : (a :: b :: xs).Nodup) (lt : xs.length+5 < i)
    (mem : Query.update x i ∈ firstLog a b xs) : x = a := by
  rw [firstLog,List.mem_append,List.mem_append] at mem
  rcases mem with (setup | ask) | delivery
  · exact early good _ setup
  · simp only [pairLog,List.mem_append,receipt,List.mem_cons,List.not_mem_nil,or_false,
      Query.update.injEq, reduceCtorEq] at ask
    omega
  · rcases List.mem_append.mp delivery with left | right
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp left
      contradiction
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp right
      contradiction

theorem no_leak (good : (a :: b :: xs).Nodup) :
    Query.compromise x v ∉ firstLog a b xs := by
  intro mem
  have choose (s : View) : v = s := (first_entries (sa := s) (sb := s) good mem).elim
    And.right And.right
  have impossible : (∅ : View) = {0} := (choose _).symm.trans (choose _)
  exact Finset.notMem_empty 0 (impossible.symm ▸ Finset.mem_singleton_self 0)

theorem history_leak (good : (a :: b :: xs).Nodup) :
    Query.compromise x v ∈ history a b xs s rs ↔
      x = a ∧ ∃ p r, (p,r) ∈ markers (xs.length+6) rs ∧
        v = s ∪ Finset.Ico (xs.length+6) (p+r) := by
  rw [history,List.mem_append,or_iff_right (no_leak good),timeline_leak]

theorem history_solo {m : Nat} {a b : Wide.User m} {xs : List (Wide.User m)}
    (good : (a :: b :: xs).Nodup) :
    Branch.Solo (xs.length+5) (history a b xs s rs) a := by
  intro i lt x mem
  rcases List.mem_append.mp mem with earlyPart | tail
  · exact first_solo good lt earlyPart
  · exact timeline_shape tail

theorem first_pair (a b : U) (xs : List U) (s : View) (rs : List Nat) :
    Query.challenge a (xs.length+5) (xs.length+4) ∈ history a b xs s rs ∧
    Query.challenge b 1 (xs.length+5) ∈ history a b xs s rs ∧
    Query.update a (xs.length+4) ∈ history a b xs s rs ∧
    Query.update b (xs.length+5) ∈ history a b xs s rs := by
  simp [history,firstLog,pairLog,receipt]

theorem history_arrived {m : Nat} {a b : Wide.User m} {xs : List (Wide.User m)}
    (good : (a :: b :: xs).Nodup) (mem : xs.length+5 ∈ s) :
    Branch.Arrived (xs.length+5) (history a b xs s rs) := by
  intro x v leak
  obtain ⟨eq,_,_,_,rfl⟩ := (history_leak good).mp leak
  subst x
  have pair := first_pair a b xs s rs
  refine ⟨_,⟨⟨b,1,pair.2.1⟩,by omega,b,pair.2.2.2⟩,Finset.mem_union_left _ mem,le_rfl,?_⟩
  intro d _ u join
  rcases List.mem_append.mp join with head | later
  · exact (first_entries (sa := ∅) (sb := ∅) good head).2.le.trans (Nat.le_succ _)
  · exact False.elim (timeline_shape later)

theorem history_checked {m : Nat} {a b : Wide.User m} {xs : List (Wide.User m)}
    {use : Wide.Select.Common.Access m} {z : Transcript (Wide.User m)}
    (good : (a :: b :: xs).Nodup) (mem : xs.length+5 ∈ s)
    (log : z.log = history a b xs s rs)
    (real : Wide.Select.Timing.Actual z.dag z.log) (safe : BeePred z.dag k z.log) :
    check (Branch.menu m q (xs.length+5)) use k z = true := by
  apply Branch.checked_solo (x := a) (by omega) real safe
  · rw [log]
    exact history_arrived good mem
  · rw [log]
    exact history_solo good

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
