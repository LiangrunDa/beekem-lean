module

public import Proofs.BeeKEM.Security.CoveringArray
public import Proofs.BeeKEM.Security.NeighborhoodPublic
public import Proofs.BeeKEM.Security.PastLogWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Cover

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L d : Nat}

open Neighborhood (Coord value)

variable (i : Slot q) (qs : List (Query (User m)))

def entry : Query (User m) → Option (Coord m q)
  | .create x 0 => some (.inl x)
  | .add _ x e => if e < i.val+1 then some (.inl x) else none
  | .compromise x _ => some (.inl x)
  | .update _ e => if 0 < e ∧ e < i.val+1 then some (.inr (Repeated.slot q e)) else none
  | _ => none

def touched : Finset (Coord m q) := (qs.filterMap (entry i)).toFinset

theorem mem_touched (a : Coord m q) :
    a ∈ touched i qs ↔ ∃ p ∈ qs, entry i p = some a := by
  simp only [touched, List.mem_toFinset, List.mem_filterMap]

theorem count : (touched i qs).card ≤ qs.length :=
  (List.toFinset_card_le (l := qs.filterMap (entry i))).trans (List.length_filterMap_le _ _)

theorem count_succ (p : Query (User m)) (seen : p ∈ qs) (skip : entry i p = none) :
    (qs.filterMap (entry i)).length + 1 ≤ qs.length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem seen
  simp only [List.filterMap_append, List.filterMap_cons, skip, List.length_append, List.length_cons]
  have ha := List.length_filterMap_le (f := entry i) (l := a)
  have hb := List.length_filterMap_le (f := entry i) (l := b)
  omega

theorem count_marked (x y : User m) (c : Nat) (mark : Query.challenge x c (i.val+1) ∈ qs)
    (sent : Query.update y (i.val+1) ∈ qs) :
    (touched i qs).card + 2 ≤ qs.length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mark
  have up : Query.update y (i.val+1) ∈ a ++ b := by simpa using sent
  have one := count_succ i (a ++ b) _ up (by simp [entry])
  have bound := List.toFinset_card_le (l := (a ++ b).filterMap (entry i))
  simp only [touched, List.filterMap_append, List.filterMap_cons, entry, List.length_append,
    List.length_cons] at one bound ⊢
  omega

variable {i qs} {x : User m} {g : DAG} {j : Slot q} {s : View}

theorem of_leak (leak : Query.compromise x s ∈ qs) : Sum.inl x ∈ touched i qs :=
  (mem_touched ..).mpr ⟨_,leak,rfl⟩

theorem of_update (early : j < i) (up : Query.update x (j.val+1) ∈ qs) :
    Sum.inr j ∈ touched i qs := by
  refine (mem_touched ..).mpr ⟨_,up,?_⟩
  simp [entry, slot_number, show j.val < i.val from early]

theorem of_initial (le : j ≤ i) (need : RequiresInitial g qs j x) :
    Sum.inl x ∈ touched i qs := by
  rw [mem_touched]
  rcases need with ⟨a,sent,ne,start|⟨e,mem,b,add⟩,old⟩
  · exact ⟨_,start,rfl⟩
  · exact ⟨_,add, by simp [entry,(g.ranked mem).trans_le (Nat.succ_le_succ le)]⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Cover
