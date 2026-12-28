module

public import Proofs.BeeKEM.Security.PhaseWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

variable {U : Type}

def InWindow (lo hi : Nat) (qs : List (Query U)) (a : U) (c i : Nat) : Prop :=
  ∃ xs ys, qs = xs ++ Query.challenge a c i :: ys ∧
    lo ≤ challengeCount xs ∧ challengeCount xs < hi

theorem windowEntry_hit (lo hi j : Nat) (r : Query U) (a : U) (c i : Nat) :
    Query.challenge a c i = windowEntry lo hi j r ↔
      r = Query.challenge a c i ∧ lo ≤ j ∧ j < hi := by
  by_cases h : lo ≤ j ∧ j < hi <;> cases r <;> simp [windowEntry,h,eq_comm]

theorem windowFrom_hit (lo hi j : Nat) (qs : List (Query U)) (a : U) (c i : Nat) :
    Query.challenge a c i ∈ windowFrom lo hi j qs ↔
      ∃ xs ys, qs = xs ++ Query.challenge a c i :: ys ∧
        lo ≤ j + challengeCount xs ∧ j + challengeCount xs < hi := by
  constructor
  · induction qs generalizing j with
    | nil => simp
    | cons r rs ih =>
      rw [windowFrom_cons,List.mem_cons,windowEntry_hit]
      rintro (⟨rfl,ok⟩ | next)
      · exact ⟨[],rs,rfl,ok⟩
      obtain ⟨xs,ys,eq,ok⟩ := ih _ next
      refine ⟨r::xs,ys,congrArg (r :: ·) eq,?_⟩
      rwa [challengeCount_cons,← Nat.add_assoc]
  · rintro ⟨xs,ys,rfl,ok⟩
    rw [windowFrom_append,windowFrom_cons,List.mem_append,List.mem_cons,windowEntry_hit]
    exact Or.inr (Or.inl ⟨rfl, ok⟩)

theorem window_hit (lo hi : Nat) (qs : List (Query U)) (a : U) (c i : Nat) :
    Query.challenge a c i ∈ window lo hi qs ↔ InWindow lo hi qs a c i := by
  simp only [window,windowFrom_hit,Nat.zero_add,InWindow]

theorem InWindow.mem {lo hi c i : Nat} {a : U} {qs : List (Query U)}
    (hit : InWindow lo hi qs a c i) : Query.challenge a c i ∈ qs := by
  obtain ⟨xs,ys,rfl,_⟩ := hit
  exact List.mem_append_right _ List.mem_cons_self

theorem InWindow.mono {lo hi lo' hi' c i : Nat} {a : U} {qs : List (Query U)}
    (hit : InWindow lo hi qs a c i) (left : lo' ≤ lo) (right : hi ≤ hi') :
    InWindow lo' hi' qs a c i := by
  obtain ⟨xs,ys,eq,start,stop⟩ := hit
  exact ⟨xs,ys,eq,left.trans start,stop.trans_le right⟩

theorem window_update (lo hi : Nat) (qs : List (Query U)) (i : Nat) :
    IsUpdate (window lo hi qs) i ↔ IsUpdate qs i :=
  exists_congr fun _ ↦ (changes (window_weakens lo hi qs)).update

end Proofs.BeeKEM.Security.Live.Phase
