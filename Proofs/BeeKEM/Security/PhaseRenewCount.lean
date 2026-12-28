module

public import Proofs.BeeKEM.Security.CommonPackTake
public import Proofs.BeeKEM.Security.PhaseWindowBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

def turn (x : User m) : Query (User m) → Bool
  | .update a (_+1) => decide (a = x)
  | _ => false

def leaked (x : User m) : Query (User m) → Bool
  | .compromise a _ => decide (a = x)
  | _ => false

def Recent (x : User m) (d : Nat) (qs : List (Query (User m))) : Prop :=
  ∃ pre post s, qs = pre ++ .compromise x s :: post ∧ post.countP (turn x) < d

def consume (x : User m) (d n : Nat) (r : Query (User m)) : Nat :=
  if leaked x r then d else if turn x r then n-1 else n

def left (x : User m) (d n : Nat) (qs : List (Query (User m))) :=
  qs.foldl (consume x d) n

theorem leaked_iff {r : Query (User m)} :
    leaked x r = true ↔ ∃ s, r = .compromise x s := by
  cases r <;> simp [leaked]

theorem recent_cons {r : Query (User m)} :
    Recent x d (r :: qs) ↔
      leaked x r = true ∧ qs.countP (turn x) < d ∨ Recent x d qs := by
  constructor
  · rintro ⟨pre,post,s,eq,c⟩
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact .inl ⟨leaked_iff.mpr ⟨_,rfl⟩,c⟩
    | cons a pre => exact .inr ⟨pre,post,s,(List.cons.inj eq).2,c⟩
  · rintro (⟨yes,c⟩ | ⟨pre,post,s,eq,c⟩)
    · obtain ⟨s,rfl⟩ := leaked_iff.mp yes
      exact ⟨[],qs,s,rfl,c⟩
    exact ⟨r :: pre,post,s,congrArg (r :: ·) eq,c⟩

theorem consume_le {n : Nat} (le : n ≤ d) (r : Query (User m)) :
    consume x d n r ≤ d := by
  unfold consume
  split_ifs <;> omega

theorem left_pos {n : Nat} (le : n ≤ d) :
    0 < left x d n qs ↔ qs.countP (turn x) < n ∨ Recent x d qs := by
  induction qs generalizing n with
  | nil => simp [left,Recent]
  | cons r qs ih =>
    change 0 < left x d (consume x d n r) qs ↔ _
    rw [ih (consume_le le r),recent_cons,List.countP_cons]
    unfold consume
    split_ifs <;> simp_all <;> first | omega | exact or_congr (by omega) Iff.rfl

theorem recent_iff : Recent x d qs ↔ 0 < left x d 0 qs := by
  simp only [left_pos (Nat.zero_le _),Nat.not_lt_zero,false_or]

end Renew
end Proofs.BeeKEM.Security.Live.Phase
