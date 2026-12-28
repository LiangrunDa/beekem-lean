module

public import Proofs.BeeKEM.Security.CommonPackSyntaxState

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

variable {U : Type} {P : Suite}

def denied (s : State U) : Answer U := ⟨s,(),0,∅,false⟩

variable [DecidableEq U]

def ordinary : State U → Request U → Answer U
  | s, .compromise u => ⟨s,(),0,s.elim ∅ fun g ↦ g.inbox u,false⟩
  | none, .create u [] => ⟨some (Public.Group.create u ()),(),0,∅,false⟩
  | some g, .add u x =>
    if ((g.tree u).key u).isSome && ((g.tree u).key x).isNone then
      result (g.issue u (.add x ()))
    else denied (some g)
  | some g, .remove u x =>
    if ((g.tree u).key u).isSome && ((g.tree u).key x).isSome && decide (u ≠ x) then
      result (g.issue u (.remove x []))
    else denied (some g)
  | some g, .update u =>
    if ((g.tree u).key u).isSome then result (g.issue u (.update u ⟨(),[]⟩ []))
    else denied (some g)
  | some g, .deliver u c x => result (g.deliver u c x)
  | s, _ => denied s

def step (s : State U) : Request U → Answer U
  | .challenge u c | .reveal u c =>
    ⟨s,(),(s.bind fun g ↦ g.index u c).getD 0,s.elim ∅ Public.Group.seen,false⟩
  | r => ordinary s r

variable (I : Public.Inputs U P) (k : Nat) (r : Request U)

theorem process (s : Option (Public.Group U P)) :
    reduce (I.process k s r) = ordinary (s.map project) r := by
  cases s with
  | none =>
    cases r with
    | create _ xs => cases xs <;> rfl
    | _ => rfl
  | some g =>
    cases r with
    | add u x =>
      rw [Public.Inputs.process,Option.map_some,ordinary,projected_some,projected_none]
      split
      · exact projected_issue g u (.add x (I.initial x))
      rfl
    | remove u x =>
      rw [Public.Inputs.process,Option.map_some,ordinary,projected_some,projected_some]
      split
      · exact projected_issue g u (.remove x ((g.tree u).direct x))
      rfl
    | update u =>
      rw [Public.Inputs.process,Option.map_some,ordinary,projected_some]
      split
      · exact projected_issue g u (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u))
      rfl
    | deliver u c x => exact projected_deliver g u x c
    | create _ xs => cases xs <;> rfl
    | _ => rfl

theorem plain (s : Public.State U P) : simplify (I.plain k s r) = step (state s) r := by
  cases r with
  | challenge | reveal => rcases s with ⟨_ | _,_⟩ <;> rfl
  | _ => exact process I k _ s.1

theorem record (s : Public.State U P) :
    r.record (step (state s) r) = r.record (I.plain k s r) := by
  rw [← plain I k]
  cases r <;> rfl

theorem next (s : Public.State U P) :
    (step (state s) r).state = state (I.plain k s r).state :=
  (congrArg Security.Answer.state (plain I k r s)).symm

theorem actual_record (s : Public.State U P) (t : Transcript U) :
    t.record r (step (state s) r) = t.record r (I.plain k s r) := by
  rw [← plain I k]
  cases r <;> rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
