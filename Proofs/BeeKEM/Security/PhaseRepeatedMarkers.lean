module

public import Proofs.BeeKEM.Security.PhaseRepeatedTimeline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def markers : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | d, r::rs => (d,r) :: markers (d+r+1) rs

variable {d i p c f : Nat} {rs : List Nat} {x : U} {s v : View}

theorem marker_bounds (mem : (p,r) ∈ markers d rs) :
    d ≤ p ∧ p+r < d + elapsed rs ∧ r ∈ rs := by
  induction rs generalizing d with
  | nil => contradiction
  | cons l ls ih =>
    rw [markers,List.mem_cons,Prod.mk.injEq] at mem
    rw [elapsed,List.mem_cons]
    rcases mem with ⟨rfl,rfl⟩ | rest
    · exact ⟨le_rfl,by omega,.inl rfl⟩
    obtain ⟨lo,hi,found⟩ := ih rest
    exact ⟨by omega,by omega,.inr found⟩

theorem marker_order (leak : (p,r) ∈ markers d rs) (hit : (i,j) ∈ markers d rs) :
    i+j < p ∨ p+r ≤ i+j := by
  induction rs generalizing d with
  | nil => contradiction
  | cons l ls ih =>
    rw [markers,List.mem_cons,Prod.mk.injEq] at leak hit
    rcases leak with ⟨rfl,rfl⟩ | rest <;> rcases hit with ⟨rfl,rfl⟩ | later
    · exact .inr le_rfl
    · have := (marker_bounds later).1
      omega
    · have := (marker_bounds rest).1
      omega
    · exact ih rest later

theorem timeline_rotated (mem : (p,r) ∈ markers d rs) (jr : j ≤ r) :
    Query.update a (p+j) ∈ timeline a d s rs := by
  induction rs generalizing d s with
  | nil => contradiction
  | cons l ls ih =>
    rw [markers,List.mem_cons,Prod.mk.injEq] at mem
    rw [timeline,List.mem_append]
    rcases mem with ⟨rfl,rfl⟩ | rest
    · left
      rcases jr.eq_or_lt with eq | lt
      · subst j
        exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_left _ (turns_mem _ _ lt))
    · exact .inr (ih rest)

theorem timeline_leak :
    Query.compromise x v ∈ timeline a d s rs ↔
      x = a ∧ ∃ p r, (p,r) ∈ markers d rs ∧ v = s ∪ Finset.Ico d (p+r) := by
  induction rs generalizing d s with
  | nil => simp [timeline,markers]
  | cons l ls ih =>
    have turnsFree : Query.compromise x v ∉ turns a d l := by
      intro mem
      obtain ⟨_,_,eq⟩ := turns_only _ _ _ mem
      contradiction
    simp only [timeline,List.mem_append,blockLog,receipt,turnsFree,false_or,List.mem_cons,
      Query.compromise.injEq, List.not_mem_nil,or_false,reduceCtorEq,ih,markers,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,eq⟩ | ⟨rfl,p,r,rest,eq⟩)
      · exact ⟨rfl,d,l,.inl ⟨rfl,rfl⟩,eq⟩
      have lo := (marker_bounds rest).1
      rw [Finset.union_assoc,Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)] at eq
      exact ⟨rfl,p,r,.inr rest,eq⟩
    · rintro ⟨rfl,p,r,(⟨rfl,rfl⟩ | rest),eq⟩
      · exact .inl ⟨rfl,eq⟩
      have lo := (marker_bounds rest).1
      refine .inr ⟨rfl,p,r,rest,?_⟩
      rwa [Finset.union_assoc,Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

theorem timeline_ask :
    Query.challenge x c f ∈ timeline a d s rs ↔
      x = a ∧ c = f ∧ ∃ p r, (p,r) ∈ markers d rs ∧ f = p+r := by
  induction rs generalizing d s with
  | nil => simp [timeline,markers]
  | cons l ls ih =>
    have turnsFree : Query.challenge x c f ∉ turns a d l := by
      intro mem
      obtain ⟨_,_,eq⟩ := turns_only _ _ _ mem
      contradiction
    simp only [timeline,List.mem_append,blockLog,receipt,turnsFree,false_or,List.mem_cons,
      Query.challenge.injEq,List.not_mem_nil,or_false,reduceCtorEq,ih,markers,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,eq,ef⟩ | ⟨rfl,rfl,p,r,rest,eq⟩)
      · exact ⟨rfl,eq.trans ef.symm,d,l,.inl ⟨rfl,rfl⟩,ef⟩
      exact ⟨rfl,rfl,p,r,.inr rest,eq⟩
    · rintro ⟨rfl,rfl,p,r,(⟨rfl,rfl⟩ | rest),eq⟩
      · exact .inl ⟨rfl,eq,eq⟩
      exact .inr ⟨rfl,rfl,p,r,rest,eq⟩

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
