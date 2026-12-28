module

public import Proofs.BeeKEM.Security.PhaseTrafficGuardCost
public import Proofs.BeeKEM.Security.GeneralSelectEntries
public import Proofs.BeeKEM.Security.GeneralRecoveryTail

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

variable {C H : Finset View} {L R : View}

def held (q k : Nat) (qs : List (Query (User m))) (x : User m) (C : Finset View) : View :=
  (Finset.Icc 1 (q+1)).filter fun e ↦
    (x,e) ∈ Scan.updates qs ∧ ∃ s ∈ C, e ∈ s ∧ Scan.issuedAfter qs s x e < k

theorem mem_held : e ∈ held q k qs x C ↔
    0 < e ∧ e ≤ q+1 ∧ Query.update x e ∈ qs ∧
    ∃ s ∈ C, e ∈ s ∧ Scan.issuedAfter qs s x e < k := by
  simp only [held, Finset.mem_filter, Finset.mem_Icc, Scan.mem_updates, and_assoc]
  rfl

@[simp] theorem held_empty : held q k qs x ∅ = ∅ := by
  ext e
  simp [mem_held]

@[simp] theorem held_union : held q k qs x (C ∪ H) = held q k qs x C ∪ held q k qs x H := by
  ext e
  simp only [mem_held, Finset.mem_union]
  constructor
  · rintro ⟨pos,bound,up,s,left|right,rest⟩
    · exact .inl ⟨pos,bound,up,s,left,rest⟩
    · exact .inr ⟨pos,bound,up,s,right,rest⟩
  · rintro (⟨pos,bound,up,s,left,rest⟩|⟨pos,bound,up,s,right,rest⟩)
    · exact ⟨pos,bound,up,s,.inl left,rest⟩
    · exact ⟨pos,bound,up,s,.inr right,rest⟩

def Interval (qs : List (Query (User m))) (x : User m) (L : View) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ d, a ≤ d → d ≤ b → Query.update x d ∈ qs → d ∈ L

theorem Interval.empty : Interval qs x ∅ := by
  intro a hit
  simp at hit

theorem Interval.one (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs) :
    Interval qs x (held q k qs x {s}) := by
  intro a low b high d h₁ h₂ up
  rw [mem_held] at low high ⊢
  obtain ⟨pos,_,_,v,vs,_,few⟩ := low
  obtain ⟨_,bound,ub,w,ws,inbox,_⟩ := high
  rw [Finset.mem_singleton] at vs ws
  subst v w
  have pos' := pos.trans_le h₁
  refine ⟨pos',h₂.trans bound,up,s,Finset.mem_singleton_self _,?_,
    (Scan.issuedAfter_antitone h₁).trans_lt few⟩
  by_contra miss
  exact h₂.not_gt (log.later leak pos' up miss b inbox ub)

def Touch (qs : List (Query (User m))) (x : User m) (L R : View) : Prop :=
  L = ∅ ∨ R = ∅ ∨ ∃ a ∈ L, ∃ b ∈ R,
    ∀ d, Query.update x d ∈ qs → min a b < d → d < max a b → False

theorem Touch.near (ha : d ∈ L) (hb : e ∈ R) (le : d ≤ e+1) (ge : e ≤ d+1) :
    Touch qs x L R :=
  .inr (.inr ⟨d,ha,e,hb,by intros; omega⟩)

theorem Touch.meet (ha : d ∈ L) (hb : d ∈ R) : Touch qs x L R :=
  .near ha hb (Nat.le_succ d) (Nat.le_succ d)

theorem Interval.union (left : Interval qs x L) (right : Interval qs x R)
    (join : Touch qs x L R) : Interval qs x (L ∪ R) := by
  rcases join with rfl|rfl|⟨a,ha,b,hb,touch⟩
  · simpa using right
  · simpa using left
  intro i hi j hj d lo hi' up
  rw [Finset.mem_union] at hi hj ⊢
  rcases hi with li|ri <;> rcases hj with lj|rj
  · exact .inl (left i li j lj d lo hi' up)
  · by_cases l : d ≤ a
    · exact .inl (left i li a ha d lo l up)
    by_cases r : b ≤ d
    · exact .inr (right b hb j rj d r hi' up)
    exact False.elim (touch d up (by omega) (by omega))
  · by_cases r : d ≤ b
    · exact .inr (right i ri b hb d lo r up)
    by_cases l : a ≤ d
    · exact .inl (left a ha j lj d l hi' up)
    exact False.elim (touch d up (by omega) (by omega))
  · exact .inr (right i ri j rj d lo hi' up)

inductive Joined (q k : Nat) (qs : List (Query (User m))) (x : User m) : Finset View → Prop where
  | empty : Joined q k qs x ∅
  | one (s : View) (leak : Query.compromise x s ∈ qs) : Joined q k qs x {s}
  | merge {C H : Finset View} (left : Joined q k qs x C) (right : Joined q k qs x H)
      (adj : Touch qs x (held q k qs x C) (held q k qs x H)) : Joined q k qs x (C ∪ H)

theorem Joined.interval (join : Joined q k qs x C) (log : EntryLog g qs) :
    Interval qs x (held q k qs x C) := by
  induction join with
  | empty => rw [held_empty]; exact .empty
  | one s leak => exact .one log leak
  | merge _ _ adj ih ih' => rw [held_union]; exact ih.union ih' adj

theorem Joined.leaks (join : Joined q k qs x C) (hit : s ∈ C) :
    Query.compromise x s ∈ qs := by
  induction join with
  | empty => simp at hit
  | one v leak => rw [Finset.mem_singleton.mp hit]; exact leak
  | merge _ _ _ ih ih' => exact (Finset.mem_union.mp hit).elim ih ih'

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
