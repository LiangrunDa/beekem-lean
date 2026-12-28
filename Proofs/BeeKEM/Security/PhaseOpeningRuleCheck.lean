module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleGraph
public import Proofs.BeeKEM.Security.PhaseOpeningRuleGood
public import Proofs.BeeKEM.Security.CommonPackSyntaxRun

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

theorem shorter {a : Nat} {tail : List (Query U)} (order : Serial a (log ++ tail)) :
    Serial a log := by
  induction log generalizing a with
  | nil => trivial
  | cons r rs ih =>
    rw [List.cons_append,Serial] at order
    rcases order with ⟨zero,rest⟩ | ⟨issued,rest⟩
    · exact .inl ⟨zero,ih rest⟩
    · exact .inr ⟨issued,ih rest⟩

variable [DecidableEq U]

def check (x : U) (d : Option Nat) (st : Syntax.State U) (history : List (Query U)) :
    Syntax.Branch U → Bool
  | .stop _ => true
  | .ask r n next =>
    let a := Syntax.step st r
    let now := r.record a
    let start := move x d now true
    allows x d (Syntax.dag a.state) history now &&
      (List.finRange n).all fun i ↦
        check x d a.state (history ++ [now]) (next i) ||
          (decide (start ≠ d) && check x start a.state (history ++ [now]) (next i))

theorem check_child {st : Syntax.State U} {a : Request U} {n : Nat}
    {next : Fin n → Syntax.Branch U}
    (ok : check u d st log (.ask a n next) = true) (i : Fin n) :
    let ans := Syntax.step st a
    let now := a.record ans
    allows u d (Syntax.dag ans.state) log now = true ∧
    ∃ f, check u (move u d now f) ans.state (log ++ [now]) (next i) = true := by
  rw [check,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  have test := ok.2 i (List.mem_finRange i)
  rw [Bool.or_eq_true,Bool.and_eq_true] at test
  rcases test with same | ⟨_,new⟩
  · refine ⟨false,?_⟩
    have stays : ∀ r : Query U, move u d r false = d := by
      intro r
      cases d <;> cases r <;> rfl
    rw [stays]
    exact same
  exact ⟨true,new⟩

theorem check_tracks {st : Syntax.State U} {b : Syntax.Branch U} {t : Transcript U}
    (ok : check u d st log b = true) (hit : t ∈ b.records st)
    (order : Serial 1 (log ++ t.log)) (time : (log ++ t.log).Pairwise Earlier)
    (start : Tracks u d t.dag log) :
    ∃ f, Tracks u f t.dag (log ++ t.log) := by
  induction b generalizing st t d log with
  | stop guess =>
    rw [Syntax.Branch.records,List.mem_singleton] at hit
    subst t
    exact ⟨d,by simpa using start⟩
  | ask r n next ih =>
    rw [Syntax.Branch.records] at hit
    obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
    obtain ⟨step,flag,go⟩ := check_child ok i
    have pass := allows_final r (agrees mem) step
    simp only [Transcript.record] at order time ⊢
    rw [List.append_cons] at order time ⊢
    exact ih i go mem order time
      (start.extend pass (shorter order) (List.pairwise_append.mp time).1 flag)

def verify (F : Syntax.Form (User m)) : Bool :=
  (List.finRange F.size).all fun i ↦
    (List.finRange (m+1)).any fun x ↦ check x none none [] (F.start i)

theorem verify_tracks {F : Syntax.Form (User m)} (ok : verify F = true)
    (hit : t ∈ F.records) (order : Serial 1 t.log) (time : t.log.Pairwise Earlier) :
    ∃ x d, Tracks x d t.dag t.log := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hit
  rw [verify,List.all_eq_true] at ok
  obtain ⟨x,_,checked⟩ := List.any_eq_true.mp (ok i (List.mem_finRange i))
  exact ⟨x, check_tracks checked mem order time (initial x _)⟩

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
