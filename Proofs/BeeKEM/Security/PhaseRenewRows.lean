module

public import Proofs.BeeKEM.Security.PhaseRenewCount
public import Proofs.BeeKEM.Security.CommonPackOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

structure Policy (m : Nat) where
  cut : Nat
  allowance : User m → Option Nat

def Eligible (R : Policy m) (qs : List (Query (User m))) (x : User m) (e : Nat) : Prop :=
  e ≤ R.cut ∨ R.allowance x = none ∨
    ∃ d pre post, R.allowance x = some d ∧ qs = pre ++ .update x e :: post ∧ Recent x d pre

def read (R : Policy m) (i : Wide.Slot q) (ys : List (Query (User m))) : Bool :=
  if i.val+1 ≤ R.cut then true else
    match ys.getLast? with
    | some (.update x _) =>
      match R.allowance x with
      | none => true
      | some d => decide (0 < left x d 0 ys.dropLast)
    | _ => false

def program (R : Policy m) (q : Nat) : Online m q 1 where
  initial _ _ := true
  read _ := read R

def chosen (R : Policy m) (qs : List (Query (User m))) (i : Wide.Slot q) : Bool :=
  read R i (throughRow i qs)

theorem before_of_split {pre post : List (Query (User m))}
    (real : Serial d (pre ++ .update x (i.val+1) :: post)) :
    beforeRow i (pre ++ .update x (i.val+1) :: post) = pre := by
  induction pre generalizing d with
  | nil => simp [beforeRow,endsAt]
  | cons a pre ih =>
    rw [List.cons_append] at real ⊢
    have lt : issued a < i.val+1 := real.lt_tail
      (r := .update x (i.val+1)) (by simp) (Nat.succ_pos _)
    have skipped := mt (endsAt_iff i a).mp lt.ne
    rw [beforeRow,ite_eq_right skipped]
    rcases real with ⟨_,tail⟩ | ⟨_,tail⟩ <;> exact congrArg (a :: ·) (ih tail)

variable {R : Policy m}

theorem eligible_iff (real : Serial 1 qs) (up : Query.update x (i.val+1) ∈ qs) :
    Eligible R qs x (i.val+1) ↔ i.val+1 ≤ R.cut ∨ R.allowance x = none ∨
      ∃ d, R.allowance x = some d ∧ Recent x d (beforeRow i qs) := by
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v,pre,post,quota,rfl,near⟩
    exact ⟨v,quota,(before_of_split real).symm ▸ near⟩
  · rintro ⟨v,quota,near⟩
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp up
    exact ⟨v,pre,post,quota,rfl,before_of_split real ▸ near⟩

theorem chosen_iff (real : Serial 1 qs) (up : Query.update x (i.val+1) ∈ qs) :
    chosen R qs i = true ↔ Eligible R qs x (i.val+1) := by
  rw [eligible_iff real up,chosen,read,real.through_eq up rfl]
  cases h : R.allowance x <;> simp [h,recent_iff]

end Renew
end Proofs.BeeKEM.Security.Live.Phase
