module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesRoutes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open Renew.BranchRule
open IdealSecret

abbrev Observe (P : Suite) (n m : Nat) := List (Live.Wave.Response (User m) P n)
abbrev Choose (P : Suite) (n m : Nat) (users : List (User m)) :=
  Observe P n m → {x // x ∈ users}

variable {users : List (User m)} {trace : Observe P n m} {bit : Bool}
    {asked : List (Request (User m))}

def walk (r : Nat) (next : Choose P n m users) (judge : Round.Judge (User m) P n) :
    Nat → (User m → Nat) → Tail (User m) P n
  | 0, _ => fun h ↦ .stop (judge h)
  | d+1, C => fun h ↦
    let u := (next h).val
    perform (walk r next judge d (raise C u r))
      (steps u r ++ [.compromise u] ++ request u (C u + r + 1)) h

def adaptive (a b : User m) (xs : List (User m)) (r d : Nat)
    (next : Choose P n m (a :: b :: xs)) (judge : Round.Judge (User m) P n) :
    Wide.Player P n m :=
  fun y ↦ perform (walk r next judge d (counters a (base xs))) (start a b xs) [y]

theorem performed {tail : Tail (User m) P n} {rs : List (Request (User m))}
    (path : Renew.BranchRule.Route (perform tail rs trace) asked bit) :
    ∃ more log, asked = rs ++ more ∧ Renew.BranchRule.Route (tail log) more bit := by
  induction rs generalizing trace asked with
  | nil => exact ⟨_,_,rfl,path⟩
  | cons u us ih =>
    rw [perform] at path
    cases path with
    | ask y rest =>
      obtain ⟨more,log,rfl,endgame⟩ := ih rest
      exact ⟨_,_,rfl,endgame⟩

theorem walked {next : Choose P n m users} {judge : Round.Judge (User m) P n}
    {C : User m → Nat} (path : Renew.BranchRule.Route (walk r next judge d C trace) asked bit) :
    ∃ work, work ⊆ users ∧ work.length = d ∧ asked = tasks r C work := by
  induction d generalizing C trace asked with
  | zero =>
    rw [walk] at path
    cases path
    exact ⟨[],List.nil_subset _,rfl,rfl⟩
  | succ d ih =>
    rw [walk] at path
    obtain ⟨more,log,rfl,tail⟩ := performed path
    obtain ⟨work,inside,size,rfl⟩ := ih tail
    exact ⟨(next trace).val :: work,List.cons_subset.mpr ⟨(next trace).property,inside⟩,
      congrArg Nat.succ size,rfl⟩

def Roster (a b : User m) (xs : List (User m)) (r d : Nat) (C : Agenda m (base xs)) : Prop :=
  C.leader = a ∧ C.second = b ∧ C.guests = xs ∧ C.r = r ∧ C.work.length = d

variable (good : (a :: b :: xs).Nodup) (r d : Nat) (next : Choose P n m (a :: b :: xs))
    (judge : Round.Judge (User m) P n)

include good

theorem schedule : Schedules (Roster a b xs r d) (adaptive a b xs r d next judge) := by
  intro y rs bit path
  obtain ⟨more,log,rfl,tail⟩ := performed path
  obtain ⟨work,inside,size,rfl⟩ := walked tail
  exact ⟨⟨a,b,xs,r,work,good,inside,rfl⟩,⟨rfl,rfl,rfl,rfl,size⟩,rfl⟩

theorem approved : Allowed (policy m (base xs)) (adaptive a b xs r d next judge) :=
  (schedule good r d next judge).allowed

theorem queries : Game.QueryBound (adaptive a b xs r d next judge) (cost xs.length r d) := by
  apply (schedule good r d next judge).bound
  rintro C ⟨_,_,people,wait,rounds⟩
  rw [Agenda.size,people,wait,rounds]

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))

theorem played :
    let T := (D.derived f).game.run (adaptive a b xs r d next judge) k w ω
    ∃ work, work ⊆ a :: b :: xs ∧ work.length = d ∧ Reached a b xs r work T := by
  obtain ⟨C,⟨first,second,other,wait,amount⟩,run⟩ := (schedule good r d next judge).reached D f k w ω
  have inc := C.members
  rw [first,second,other] at inc run
  rw [wait] at run
  exact ⟨C.work,inc,amount,run⟩

theorem count_safe :
    let T := (D.derived f).game.run (adaptive a b xs r d next judge) k w ω
    challengeCount T.log = d+1 ∧ (BeePred T.dag k T.log ↔ d = 0 ∨ 0 < k ∧ k ≤ r) := by
  obtain ⟨work,_,rfl,path⟩ := played good r d next judge D f k w ω
  exact ⟨path.count,by rw [path.safe_iff,List.length_eq_zero_iff]⟩

theorem original_safe :
    let T := D.controller.source.game.run (adaptive a b xs r d next judge) k w ω
    challengeCount T.log = d+1 ∧ (BeePred T.dag k T.log ↔ d = 0 ∨ 0 < k ∧ k ≤ r) := by
  rw [←D.original_run]
  exact count_safe good r d next judge D Data.unchanged k w ω

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
