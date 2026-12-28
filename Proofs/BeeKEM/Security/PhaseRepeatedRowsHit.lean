module

public import Proofs.BeeKEM.Security.PhaseRepeatedRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

def RestoredAt (d : Nat) (rs : List Nat) (op : Nat) :=
  ∃ p r, (p,r) ∈ markers d rs ∧ op = p+r

theorem restored_cons {op r : Nat} :
    RestoredAt d (r :: rs) op ↔
    op = d+r ∨ RestoredAt (d+r+1) rs op := by
  simp only [RestoredAt,markers,List.mem_cons,Prod.mk.injEq]
  constructor
  · rintro ⟨p,u,(⟨rfl,rfl⟩|mem),eq⟩
    · exact .inl eq
    · exact .inr ⟨p,u,mem,eq⟩
  · rintro (eq | ⟨p,u,mem,eq⟩)
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,eq⟩
    · exact ⟨p,u,.inr mem,eq⟩

theorem before_restore {op : Nat} (hit : RestoredAt d rs op) : d ≤ op := by
  obtain ⟨p,r,mem,rfl⟩ := hit
  exact (marker_bounds mem).1.trans (Nat.le_add_right _ _)

theorem decision_block (a : User m) (r : Nat) (z : View) (qs : List (Query (User m)))
    (le : d ≤ i.val+1) :
    decision i false (blockLog a d r z ++ qs) =
      if d+r ≤ i.val+1 then
        if d+r = i.val+1 then true else decision i false qs
      else false := by
  rw [blockLog,List.append_assoc,List.append_assoc,skip_turns a d r le]
  simp only [receipt,List.cons_append,List.nil_append,decision_cons,endsAt,flag,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]

theorem decision_timeline (a : User m) (s : View) (rs : List Nat) (le : d ≤ i.val+1) :
    decision i false (timeline a d s rs) = true ↔ RestoredAt d rs (i.val+1) := by
  induction rs generalizing d s with
  | nil => simp [timeline,decision,monitor,beforeRow,RestoredAt,markers]
  | cons r rs ih =>
    rw [timeline,decision_block _ _ _ _ le,restored_cons]
    by_cases eq : d+r = i.val+1
    · simp [eq]
    by_cases next : d+r ≤ i.val+1
    · rw [ite_eq_left next,ite_eq_right eq,or_iff_right (Ne.symm eq)]
      exact ih _ (by omega)
    · rw [ite_eq_right next]
      refine iff_of_false Bool.false_ne_true ?_
      rintro (same | later)
      · omega
      have := before_restore later
      omega

theorem exact_selection (a b : User m) (xs : List (User m)) (s : View) (rs : List Nat) :
    choose (xs.length+5) i (beforeRow i (history a b xs s rs)) = true ↔
      i.val+1 ≤ xs.length+5 ∨ RestoredAt (xs.length+6) rs (i.val+1) := by
  rw [choose,Bool.or_eq_true,decide_eq_true_eq]
  by_cases le : i.val+1 ≤ xs.length+5
  · exact iff_of_true (.inl le) (.inl le)
  rw [or_iff_right le,or_iff_right le]
  change decision i false (firstLog a b xs ++ timeline a (xs.length+6) s rs) = true ↔ _
  rw [skip_first _ _ _ (by omega),decision_timeline _ _ _ (by omega)]

theorem selected_iff (good : (a :: b :: xs).Nodup) :
    choose (xs.length+5) i (beforeRow i (history a b xs s rs)) = true ↔
      i.val+1 ≤ xs.length+5 ∨ Checkpoint (history a b xs s rs) (i.val+1) := by
  rw [exact_selection]
  by_cases le : i.val+1 ≤ xs.length+5
  · exact iff_of_true (.inl le) (.inl le)
  rw [or_iff_right le,or_iff_right le]
  constructor
  · rintro ⟨p,r,mem,eq⟩
    refine ⟨⟨a,i.val+1,List.mem_append_right _ (timeline_ask.mpr ⟨rfl,rfl,p,r,mem,eq⟩)⟩,
      Nat.succ_pos _,a,List.mem_append_right _ ?_⟩
    rw [eq]
    exact timeline_rotated mem le_rfl
  · rintro ⟨⟨x,c,mem⟩,_⟩
    rcases List.mem_append.mp mem with early | rest
    · have bound : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+4+1 :=
        first_entries (sa := s) (sb := s) good early
      omega
    · exact (timeline_ask.mp rest).2.2

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
