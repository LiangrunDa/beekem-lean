module

public import Proofs.BeeKEM.Security.CommonPackSyntaxRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

variable {U : Type} {P : Suite}

abbrev State (U : Type) := Option (Public.Group U UnitSuite)
abbrev Answer (U : Type) := Security.Answer (State U) Unit

def project (g : Public.Group U P) : Public.Group U UnitSuite :=
  ⟨skeleton g.net,g.seen,g.author,g.inbox,g.closed,g.sub,g.localClosed⟩

def state (s : Public.State U P) : State U := s.1.map project

def simplify (a : Public.Frame U P) : Answer U :=
  ⟨state a.state,(),a.op,a.seen,false⟩

def reduce (a : Public.Change U P) : Answer U :=
  ⟨a.state.map project,(),a.op,a.seen,false⟩

def result (a : Public.Change U UnitSuite) : Answer U :=
  ⟨a.state,(),a.op,a.seen,false⟩

def dag (s : State U) : DAG := Public.graph (s,∅)

theorem dag_project (s : Public.State U P) : dag (state s) = Public.graph s := by
  rcases s with ⟨_ | g,used⟩ <;> rfl

variable (g : Public.Group U P) (u x : U) (i c : Nat) (a : Message U P)

theorem projected_network :
    skeleton (g.network u a) = (project g).network u (erase a) := by
  simp only [skeleton,Public.Group.network,Network.mk.injEq]
  refine ⟨rfl,rfl,trivial,?_⟩
  funext j
  rw [show (project g).rank = g.rank from rfl]
  split <;> rfl

variable [DecidableEq U]

theorem projected_publish : project (g.publish u a) = (project g).publish u (erase a) := by
  have eq := projected_network g u a
  unfold project Public.Group.publish
  congr 1

theorem projected_receive (hi : i ∈ g.seen) :
    project (g.receive x i hi) = (project g).receive x i hi := rfl

theorem projected_some : (((project g).tree u).key x).isSome = ((g.tree u).key x).isSome :=
  present g.net (g.inbox u) x

theorem projected_none : (((project g).tree u).key x).isNone = ((g.tree u).key x).isNone := by
  simpa only [Option.not_isSome] using congrArg (!·) (projected_some g u x)

theorem projected_invited : (project g).invited x i = g.invited x i := by
  have msg : (project g).net.msg i = erase (g.net.msg i) := rfl
  unfold Public.Group.invited
  rw [msg]
  cases g.net.msg i with
  | add y _ =>
    rw [Bool.eq_iff_iff]
    simp only [erase,project,show (skeleton g.net).dag = g.net.dag from rfl,Bool.and_eq_true,
      decide_eq_true_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
    rw [present]
  | _ => rfl

theorem projected_ready : (project g).ready x i = g.ready x i := by
  rw [Public.Group.ready,Public.Group.ready,projected_invited]
  rw [show (project g).net = skeleton g.net from rfl,present]
  rfl

theorem projected_issue :
    reduce (g.issue u a) = result ((project g).issue u (erase a)) := by
  simp only [reduce,Public.Group.issue,result,Option.map_some,projected_publish]
  rfl

theorem projected_deliver :
    reduce (g.deliver u c x) = result ((project g).deliver u c x) := by
  simp only [Public.Group.deliver,show (project g).index u c = g.index u c from rfl,
    show (project g).seen = g.seen from rfl]
  cases g.index u c with
  | none => rfl
  | some j =>
    simp only [projected_ready]
    split_ifs <;> rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
