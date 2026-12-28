module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsUse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

variable {xs ys : List View}

def place (k : Nat) (qs : List (Query (User m))) (x : User m) (s : View) :
    List (List View) → List (List View)
  | (v :: vs) :: tail =>
    if (Scan.personalEvents qs v x \ Scan.personalEvents qs s x).card ≤ k
    then (s :: v :: vs) :: tail else [s] :: (v :: vs) :: tail
  | other => [s] :: other

def split (k : Nat) (qs : List (Query (User m))) (x : User m) (xs : List View) :=
  xs.foldr (place k qs x) []

theorem place_flatten (ls : List (List View)) :
    (place k qs x s ls).flatten = s :: ls.flatten := by
  match ls with
  | [] => rfl
  | [] :: _ => rfl
  | (_ :: _) :: _ => rw [place]; split <;> rfl

theorem split_flatten (xs : List View) : (split k qs x xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => exact (place_flatten (k := k) (qs := qs) (x := x) _).trans (congrArg (s :: ·) ih)

theorem place_gap {ls : List (List View)} (h : ∀ a ∈ ls, a.IsChain (Gap k qs x)) :
    ∀ a ∈ place k qs x s ls, a.IsChain (Gap k qs x) := by
  intro a hit
  match ls with
  | [] | [] :: _ =>
    rcases List.mem_cons.mp hit with rfl|tail
    · exact .singleton _
    · exact h _ tail
  | (v :: vs) :: tail =>
    rw [place] at hit
    split at hit
    · rename_i gap
      rcases List.mem_cons.mp hit with rfl|m
      · exact List.isChain_cons_cons.mpr ⟨gap,h _ (by simp)⟩
      · exact h _ (List.mem_cons_of_mem _ m)
    · rcases List.mem_cons.mp hit with rfl|m
      · exact .singleton _
      · exact h _ m

theorem split_gap (hit : ys ∈ split k qs x xs) : ys.IsChain (Gap k qs x) := by
  induction xs generalizing ys with
  | nil => exact absurd hit (List.not_mem_nil)
  | cons s xs ih => exact place_gap (s := s) (ls := split k qs x xs) (fun _ h ↦ ih h) ys hit

theorem split_sub (hit : ys ∈ split k qs x xs) : ys.Sublist xs := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem hit
  rw [← split_flatten (k := k) (qs := qs) (x := x) xs,eq,List.flatten_append,List.flatten_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

def blocks (k : Nat) (qs : List (Query (User m))) : List (User m × List View) :=
  (List.finRange (m+1)).flatMap fun x ↦
    (split k qs x (records qs x)).map fun vs ↦ (x,vs)

theorem mem_blocks : (x,ys) ∈ blocks k qs ↔ ys ∈ split k qs x (records qs x) := by
  simp [blocks]

theorem covered_by_blocks (leak : Query.compromise x s ∈ qs) :
    ∃ ys, (x,ys) ∈ blocks k qs ∧ s ∈ ys := by
  have hit := mem_records.mpr leak
  rw [← split_flatten (k := k) (qs := qs) (x := x) (records qs x),List.mem_flatten] at hit
  obtain ⟨ys,inbox,mem⟩ := hit
  exact ⟨ys,mem_blocks.mpr inbox,mem⟩

theorem Spaced.of_blocks (h : (blocks k qs).length ≤ r) : Spaced r k qs := by
  let z : Chains m r := fun j ↦ if ht : j.val < (blocks k qs).length then
      (blocks k qs)[j.val]
    else (0,[])
  have listed (j : Fin r) : z j ∈ blocks k qs ∨ (z j).2 = [] := by
    unfold z
    split
    · exact .inl (List.getElem_mem _)
    · exact .inr rfl
  refine ⟨z,?_,?_,?_⟩
  · intro u v leak
    obtain ⟨ys,hit,mem⟩ := covered_by_blocks (k := k) leak
    obtain ⟨l,lt,eq⟩ := List.mem_iff_getElem.mp hit
    let i : Fin r := ⟨l,lt.trans_le h⟩
    have chosen : z i = (u,ys) := (dite_eq_left (show i.val < (blocks k qs).length from lt)).trans eq
    exact ⟨i,by rw [chosen],by rw [chosen];exact mem⟩
  · intro l
    rcases listed l with hit|blank
    · exact split_sub (mem_blocks.mp hit)
    · rw [blank]; exact List.nil_sublist _
  · intro l
    rcases listed l with hit|blank
    · exact split_gap (mem_blocks.mp hit)
    · rw [blank]; exact .nil

theorem Spaced.grow {d : Nat} (h : Spaced r k qs) (le : k ≤ d) : Spaced r d qs := by
  obtain ⟨z,cover,sub,gap⟩ := h
  exact ⟨z,cover,sub,fun l ↦ (gap l).imp (fun _ _ short ↦ Nat.le_trans short le)⟩

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
