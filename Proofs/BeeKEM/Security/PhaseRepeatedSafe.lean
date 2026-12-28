module

public import Proofs.BeeKEM.Security.PhaseRepeatedHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}
variable {d i p c f : Nat} {rs : List Nat} {x : U} {s v : View}

variable [DecidableEq U] (I : Public.Inputs U P) {g : Public.Group U P}
    (h : Growing.Joined a b xs v (xs.length+4) g)

local notation "start" => (xs.length+6)
local notation "G" => Network.dag (Public.Group.net (last I a g rs))
local notation "Y" => history a b xs g.seen rs

include h

theorem past (lo : start ≤ i) (hi : i < start + elapsed rs) :
    (G).past i = g.seen ∪ Finset.Ico start i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have rank : g.rank = start := h.next
  have old := rotate.past I g a (show j < elapsed rs by omega)
  rw [rank,h.sync a List.mem_cons_self] at old
  exact old

theorem cleanup (mem : (p,r) ∈ markers start rs) :
    Window G (g.seen ∪ Finset.Ico start p)
      (g.seen ∪ Finset.Ico start (p+r)) p r := by
  obtain ⟨lower,upper,_⟩ := marker_bounds mem
  refine ⟨?_,?_⟩
  · rw [Finset.union_assoc,Finset.Ico_union_Ico_eq_Ico lower (by omega)]
  · intro j lt
    rw [past I h (by omega) (by omega),Finset.union_assoc,
      Finset.Ico_union_Ico_eq_Ico lower (by omega)]

theorem class_target (mem : (p,r) ∈ markers start rs) (hit : Query.challenge x c i ∈ Y) :
    i ∈ g.seen ∪ Finset.Ico start p ∨ (p+r ≤ i ∧ i < start + elapsed rs) := by
  rcases List.mem_append.mp hit with first | tail
  · left
    apply Finset.mem_union_left
    rcases (first_entries (sa := ∅) (sb := ∅) h.distinct first) with rfl | rfl
    · exact h.firstMem
    · exact h.secondMem
  obtain ⟨_,_,u,l,other,eq⟩ := timeline_ask.mp tail
  obtain ⟨low,high,_⟩ := marker_bounds other
  rcases marker_order mem other with before | after
  · exact .inl (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  · exact .inr ⟨by omega,by omega⟩

theorem restored (mem : (p,r) ∈ markers start rs)
    (after : p+r ≤ i) (bound : i < start + elapsed rs)
    (seen : j ∈ g.seen ∪ Finset.Ico start (p+r)) : PCS G Y i a j := by
  obtain ⟨lower,upper,_⟩ := marker_bounds mem
  refine ⟨p+r,List.mem_append_right _ (timeline_rotated mem le_rfl),?_,?_⟩
  · rwa [past I h (by omega) upper]
  · apply Finset.mem_insert.mpr
    rcases after.eq_or_lt with eq | lt
    · exact .inl eq
    rw [past I h (by omega) bound]
    exact .inr (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,lt⟩))

theorem safe (pos : 0 < k) (wait : ∀ r ∈ rs, k ≤ r) : BeePred G k Y := by
  intro u c i hit x s leak o lastSeen
  obtain ⟨eq,p,r,mem,shape⟩ := (history_leak h.distinct).mp leak
  subst s x
  rcases class_target h mem hit with early | ⟨lo,hi⟩
  · exact .inl ((cleanup I h mem).forward
      (fun _ hj ↦ List.mem_append_right _ (timeline_rotated mem hj.le))
      pos (wait r (marker_bounds mem).2.2) early lastSeen)
  · exact .inr (.inl (restored I h mem lo hi (ctou_seen lastSeen).1))

theorem concurrent :
    Concurrent G (xs.length+4) (xs.length+5) := by
  have old := rotate.old I g a (elapsed rs)
  rw [Concurrent,last,old.past _ h.firstMem,old.past _ h.secondMem]
  exact h.toParallel.concurrent

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
