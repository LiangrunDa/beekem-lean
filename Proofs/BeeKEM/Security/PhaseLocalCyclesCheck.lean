module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesPermit
public import Proofs.BeeKEM.Security.PhaseRenewBranchPlayer
public import Proofs.BeeKEM.Security.CommonPackSyntaxPacking

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew.BranchRule

open Wide Wide.Select Wide.Select.Common.Pack

variable {m : Nat} {pre : List (Query (User m))}

open Opening.PublicRule (agrees)

variable {st : Syntax.State (User m)} {rs : List (Request (User m))}
    {T : Transcript (User m)} {R : Renew.Policy m}

theorem of_line (hit : T ∈ (Syntax.line rs).records st) (ok : Steps R T.dag pre T.log) :
    check R st pre (Syntax.line rs) = true := by
  induction rs generalizing st pre T with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil =>
      rw [Syntax.line,Syntax.Branch.records] at hit
      obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
      rw [Syntax.line,check,Bool.and_eq_true,List.all_eq_true]
      exact ⟨(current r (agrees mem)).mpr (cons.mp ok).1,fun _ _ ↦ rfl⟩
    | cons z rest =>
      rw [Syntax.line,Syntax.Branch.records] at hit
      obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
      rw [Syntax.line,check,Bool.and_eq_true,List.all_eq_true]
      exact ⟨(current r (agrees mem)).mpr (cons.mp ok).1,fun _ _ ↦ ih mem (cons.mp ok).2⟩

theorem of_reference (nonempty : rs ≠ [])
    (ok :
      let T := ((Syntax.reference m).derived Data.unchanged).game.run
        (Growing.play rs (fun _ ↦ true)) 1 (fun _ ↦ false) ((),fun _ _ ↦ false)
      LocalRule R T.dag T.log) : check R none [] (Syntax.line rs) = true := by
  have allows : (Syntax.lines (fun _ : Fin 1 ↦ rs)).Allows
      (Growing.play (P := Syntax.UnitSuite) (n := 0) rs (fun _ ↦ true)) :=
    fun _ ↦ ⟨⟨0,Nat.zero_lt_one⟩,Syntax.allows_perform _ _ _ nonempty⟩
  have hit := allows.derived 1 (Syntax.reference m) Data.unchanged ()
    (fun _ _ ↦ false) (fun _ ↦ false)
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp hit
  exact of_line mem ok

end Renew.BranchRule

namespace LocalCycles
open Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n : Nat} {P : Suite} {a b : User m} {xs work : List (User m)}

open Renew.BranchRule

theorem checked (good : (a :: b :: xs).Nodup) (members : work ⊆ a :: b :: xs) (r : Nat) :
    Renew.BranchRule.check (policy m (base xs)) none [] (Syntax.line (requests a b xs r work)) = true := by
  apply of_reference (nonempty a b xs r work)
  obtain ⟨rows,_,log,track⟩ := reached (Syntax.reference m) Data.unchanged 1
    (fun _ ↦ false) ((),fun _ _ ↦ false) (fun _ ↦ true) good members r
  dsimp only
  unfold player at log
  rw [log]
  exact track.permitted

theorem allowed (good : (a :: b :: xs).Nodup) (members : work ⊆ a :: b :: xs)
    (r : Nat) (judge : Round.Judge (User m) P n) :
    Allowed (policy m (base xs)) (player a b xs r work judge) :=
  fun _ ↦ follows_of_check (LocalCycles.checked good members r) (Syntax.allows_perform _ _ _ (nonempty a b xs r work))

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
