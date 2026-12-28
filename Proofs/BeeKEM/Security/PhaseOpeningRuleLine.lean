module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleReverse
public import Proofs.BeeKEM.Security.CommonPackSyntaxList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

variable [DecidableEq U] {st : Syntax.State U}

theorem allows_now (r : Request U) (ok : Agrees (Syntax.step st r).state g)
    (check : allows u d g log (r.record (Syntax.step st r)) = true) :
    allows u d (Syntax.dag (Syntax.step st r).state) log
      (r.record (Syntax.step st r)) = true := by
  rw [allows,Bool.and_eq_true] at check ⊢
  refine ⟨?_,check.2⟩
  have now := check.1
  cases h : r.record (Syntax.step st r) with
  | update a j =>
    by_cases pos : 0 < j
    · rw [h,sender,ok j (update_assigned _ _ h pos)] at now
      exact now
    simp [sender,Nat.eq_zero_of_not_pos pos]
  | _ => rfl

theorem Tracks.allows {tail : List (Query U)} (h : Tracks u d g (log ++ r :: tail))
    (order : Serial 1 (log ++ r :: tail)) :
    allows u (active u d log) g log r = true := by
  rw [PublicRule.allows,Bool.and_eq_true,List.all_eq_true]
  exact ⟨h.sender order,fun _ old ↦ h.pair order old⟩

theorem check_line {rs : List (Request U)} {t : Transcript U}
    (hit : t ∈ (Syntax.line rs).records st) (order : Serial 1 (log ++ t.log))
    (ok : Tracks u d t.dag (log ++ t.log)) :
    check u (active u d log) st log (Syntax.line rs) = true := by
  induction rs generalizing st log t with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil =>
      rw [Syntax.line,Syntax.Branch.records] at hit
      obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
      rw [Syntax.line,check,Bool.and_eq_true,List.all_eq_true]
      exact ⟨allows_now r (agrees mem) (ok.allows order), fun _ _ ↦ rfl⟩
    | cons z rest =>
      rw [Syntax.line,Syntax.Branch.records] at hit
      obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
      rw [Syntax.line,check,Bool.and_eq_true,List.all_eq_true]
      refine ⟨allows_now r (agrees mem) (ok.allows order),?_⟩
      let ans := Syntax.step st r
      have step := active_step u d log (r.record ans) (fun e he ↦ (ok.issued e he).1)
      simp only [Transcript.record] at order ok
      rw [List.append_cons] at order ok
      have ready := ih mem order ok
      intro _ _
      rw [Bool.or_eq_true,Bool.and_eq_true]
      rcases step with same | ⟨eq,ne⟩
      · rw [same] at ready
        exact .inl ready
      · rw [eq] at ready
        exact .inr ⟨decide_eq_true ne,ready⟩

theorem line_iff {rs : List (Request U)} {t : Transcript U}
    (hit : t ∈ (Syntax.line rs).records none) (order : Serial 1 t.log) (time : t.log.Pairwise Earlier) :
    check u none none [] (Syntax.line rs) = true ↔ ∃ d, Tracks u d t.dag t.log := by
  refine ⟨fun h ↦ check_tracks h hit order time (initial _ _),?_⟩
  rintro ⟨d,h⟩
  have z := check_line (log := []) hit order h
  cases d <;> exact z

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
