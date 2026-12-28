module

public import Proofs.BeeKEM.Security.PhaseRenewBranchPlayer
public import Proofs.BeeKEM.Security.CommonPackSyntaxList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew.BranchRule

open Wide Wide.Select.Common.Pack

variable {m : Nat} {U R Ω S : Type} {a : Strategy U R}
    {rs : List (Request U)} {b : Bool}

inductive Route : Strategy U R → List (Request U) → Bool → Prop
  | done (b : Bool) : Route (.stop b) [] b
  | ask {r : Request U} {next : R → Strategy U R} (y : R)
      {tail : List (Request U)} {b : Bool} (rest : Route (next y) tail b) :
      Route (.ask r next) (r :: tail) b

theorem route_exists [Nonempty R] (a : Strategy U R) : ∃ rs b, Route a rs b := by
  induction a with
  | stop b => exact ⟨_,_,.done b⟩
  | ask r go ih =>
    obtain ⟨y⟩ := ‹Nonempty R›
    obtain ⟨_,_,h⟩ := ih y
    exact ⟨_,_,.ask y h⟩

theorem execute_route (G : Game U Ω S R) (k : Nat) (ω : Ω) (w : Nat → Bool)
    (j : Nat) (s : S) (a : Strategy U R) :
    ∃ rs b, Route a rs b ∧
      G.execute k ω w j s a = G.execute k ω w j s (Syntax.linear b rs) := by
  induction a generalizing j s with
  | stop b => exact ⟨_,_,.done b,rfl⟩
  | ask r go ih =>
    let ans := G.call k ω s r (if r.cost = 0 then none else some (w j))
    obtain ⟨rs,b,path,eq⟩ := ih ans.reply (j+r.cost) ans.state
    exact ⟨_,_,.ask _ path,congrArg (fun t ↦ Transcript.record t r ans) eq⟩

theorem run_route (G : Game U Ω S R) (A : Game.Player U R)
    (k : Nat) (ω : Ω) (w : Nat → Bool) :
    ∃ rs b, Route (A (G.init k ω).2) rs b ∧
      G.run A k w ω = G.run (fun _ ↦ Syntax.linear b rs) k w ω :=
  execute_route G k ω w 0 (G.init k ω).1 _

theorem within_routes [Nonempty R] {d : Nat}
    (short : ∀ rs b, Route a rs b → rs.length ≤ d) : a.Within d := by
  induction a generalizing d with
  | stop => trivial
  | ask r go ih =>
    cases d with
    | zero =>
      obtain ⟨rs,b,h⟩ := route_exists (.ask r go)
      cases h with
      | ask y rest => exact (Nat.not_succ_le_zero _ (short _ _ (.ask y rest))).elim
    | succ d =>
      intro y
      exact ih y (fun _ _ rest ↦ Nat.le_of_succ_le_succ (short _ _ (.ask y rest)))

theorem follows_routes [Nonempty R] {rule : Policy m} {a : Strategy (User m) R}
    {st : Syntax.State (User m)} {pre : List (Query (User m))}
    (ok : ∀ rs b, Route a rs b → Follows rule st pre (Syntax.linear (R := R) b rs)) :
    Follows rule st pre a := by
  induction a generalizing st pre with
  | stop => trivial
  | ask r go ih =>
    obtain ⟨y⟩ := ‹Nonempty R›
    obtain ⟨_,_,somePath⟩ := route_exists (go y)
    exact ⟨(ok _ _ (.ask y somePath)).1,fun z ↦ ih z (fun _ _ path ↦ (ok _ _ (.ask z path)).2 z)⟩

end Renew.BranchRule
end Proofs.BeeKEM.Security.Live.Phase
