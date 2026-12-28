module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSyntax

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Dyad

open Wide Wide.Select.Common.Pack Script.Requests

def requests : List (Request (User 1)) :=
 [.create 0 [], .add 0 1, .deliver 0 2 1,
 .update 0, .update 1, .challenge 0 3, .challenge 1 1,
 .deliver 0 3 1, .deliver 1 1 0,
 .update 0, .update 1,.compromise 0, .compromise 1]
def schedule : Schedule 1 1 := fun _ ↦ requests.filter keep
def form := Syntax.lines (fun _ : Fin 1 ↦ requests)

def expected : List (Query (User 1)) :=
 [.create 0 0, .add 0 1 1, .deliver 0 2 1,
 .update 0 2, .update 1 3, .challenge 0 3 2, .challenge 1 1 3,
 .deliver 0 3 1, .deliver 1 1 0, .update 0 4, .update 1 5,
 .compromise 0 {1,2,3,4}, .compromise 1 {1,2,3,5}]

def opening := (Observe.run Observe.start (requests.take 5)).value

def invited : Public.Group (User 1) Syntax.UnitSuite :=
  (Public.Group.create 0 ()).publish 0 (.add 1 ())

def members := invited.receive 1 1 (by decide +kernel)
def updated := members.publish 0 (.update 0 ⟨(),[]⟩ [])
def g := updated.publish 1 (.update 1 ⟨(),[]⟩ [])

theorem welcome : invited.index 0 2 = some 1 := by
  have sent : invited.seen.filter (fun i ↦ invited.author i = 0) = {1} := by decide +kernel
  rw [Public.Group.index,Public.Group.sent,sent,Finset.sort_singleton]
  decide +kernel

theorem opened : (Syntax.step (some invited) (.deliver 0 2 1)).state = some members := by
  have hs : 1 ∈ invited.seen := by decide +kernel
  have ok : invited.ready 1 1 = true := by decide +kernel
  simp only [Syntax.step,Syntax.ordinary,Syntax.result,Public.Group.deliver,welcome,
    dite_eq_left hs,ok,ite_true,members]

theorem indexB : g.index 1 1 = some 3 := by
  have sent : g.seen.filter (fun i ↦ g.author i = 1) = {3} := by decide +kernel
  rw [Public.Group.index,Public.Group.sent,sent,Finset.sort_singleton]
  decide +kernel

def openedLog : List (Query (User 1)) :=
  [.update 1 3,.update 0 2,.deliver 0 2 1,.add 0 1 1,.create 0 0]

theorem at_five : opening.s = some g ∧ opening.logRev = openedLog := by
  have q : (Observe.run Observe.start (requests.take 2)).value.s = some invited := by
    let root : Public.Group (User 1) Syntax.UnitSuite := Public.Group.create 0 ()
    have ev2 : Syntax.step (some root) (.add 0 1) =
        ⟨some invited, (), root.rank, invited.seen, false⟩ := by
      rw [Syntax.step,Syntax.ordinary,ite_eq_left (by unfold root; decide +kernel)]
      · rfl
      all_goals simp
    change (Syntax.step (some root) (.add 0 1)).state = _
    rw [ev2]
  have fourth : ((members.tree 0).key 0).isSome = true := by decide +kernel
  have fifth : ((updated.tree 1).key 1).isSome = true := by decide +kernel
  have ev4 : Syntax.step (some members) (.update 0) =
      ⟨some updated, (), members.rank, updated.seen, false⟩ := by
    rw [Syntax.step,Syntax.ordinary,ite_eq_left fourth]
    · rfl
    all_goals simp
  have ev5 : Syntax.step (some updated) (.update 1) =
      ⟨some g, (), updated.rank, g.seen, false⟩ := by
    rw [Syntax.step,Syntax.ordinary,ite_eq_left fifth]
    · rfl
    all_goals simp
  have sep : requests.take 5 = requests.take 2 ++ [.deliver 0 2 1,.update 0,.update 1] := rfl
  rw [opening,sep,Observe.run_append]
  simp only [Observe.run,Observe.step,q,opened,ev4,ev5,true_and]
  apply (Labeling.sameLog_iff _ _).mp
  decide +kernel

theorem index : g.index 0 3 = some 2 := by
  have sent : g.seen.filter (fun i ↦ g.author i = 0) = {2,1} := by decide +kernel
  rw [Public.Group.index,Public.Group.sent,sent,
    Finset.sort_insert _ (by simp) (by decide), Finset.sort_singleton]
  decide +kernel

def seen : View := {1,2,3}

theorem both (x : User 1) : ((g.net.materialize seen).key x).isSome = true := by
  have fork : g.net.dag.Fork seen := by unfold DAG.Fork; decide +kernel
  have batch : g.net.dag.batch seen = {2,3} := by decide +kernel
  have before : g.net.dag.prior seen = {1} := by decide +kernel
  have payload : g.net.payload seen = [g.net.msg 2, g.net.msg 3] := by
    rw [Network.payload,batch,Finset.sort_insert _ (by simp) (by decide),Finset.sort_singleton]
    rfl
  rw [Network.at_fork fork,before,payload]
  fin_cases x <;> decide +kernel

def g8 := g.receive 1 2 (by decide +kernel)
def g9 := g8.receive 0 3 (by decide +kernel)
def g10 := g9.publish 0 (.update 0 ⟨(),[]⟩ [])

theorem readyLeft : g.ready 1 2 = true := by
  have merge : g.merge 1 2 1 = seen := by decide +kernel
  rw [Public.Group.ready,merge,both]; decide +kernel

theorem readyRight : g8.ready 0 3 = true := by
  have merge : g8.merge 0 3 0 = seen := by decide +kernel
  rw [Public.Group.ready,merge]
  change (decide _ && ((g.net.materialize seen).key 0).isSome && _) = true
  rw [both]; decide +kernel

theorem lateLeft : ((g9.tree 0).key 0).isSome = true := by
  have merge : g9.inbox 0 = seen := by decide +kernel
  rw [Public.Group.tree,merge]
  exact both _

theorem lateRight : ((g10.tree 1).key 1).isSome = true := by
  have old := (g9.unchanged 0 (.update 0 ⟨(),[]⟩ [])).materialize
  change g10.net.materialize g9.seen = g9.net.materialize g9.seen at old
  have merge : g10.inbox 1 = g9.seen := by decide +kernel
  have full : g9.seen = seen := by decide +kernel
  rw [Public.Group.tree,merge,old,full]
  exact both _

theorem next8 : (Syntax.step (some g) (.deliver 0 3 1)).state = some g8 := by
  have seen' : 2 ∈ g.seen := by decide +kernel
  simp only [Syntax.step,Syntax.ordinary,Syntax.result,Public.Group.deliver,index,
    dite_eq_left seen',readyLeft,ite_true,g8]

theorem next9 : (Syntax.step (some g8) (.deliver 1 1 0)).state = some g9 := by
  have seen' : 3 ∈ g8.seen := by decide +kernel
  have index' : g8.index 1 1 = some 3 := indexB
  simp only [Syntax.step,Syntax.ordinary,Syntax.result,Public.Group.deliver,index',
    dite_eq_left seen',readyRight,ite_true,g9]

theorem next10 : Syntax.step (some g9) (.update 0) =
    ⟨some g10, (), g9.rank, g10.seen, false⟩ := by
  rw [Syntax.step,Syntax.ordinary,ite_eq_left lateLeft]
  · rfl
  all_goals simp

def g11 := g10.publish 1 (.update 1 ⟨(),[]⟩ [])

theorem next11 : Syntax.step (some g10) (.update 1) =
    ⟨some g11, (), g10.rank, g11.seen, false⟩ := by
  rw [Syntax.step,Syntax.ordinary,ite_eq_left lateRight]
  · rfl
  all_goals simp

theorem next6 : Syntax.step (some g) (.challenge 0 3) =
    ⟨some g, (), 2, g.seen, false⟩ := by
  rw [Syntax.step,Option.bind_some,index]; rfl

theorem next7 : Syntax.step (some g) (.challenge 1 1) =
    ⟨some g, (), 3, g.seen, false⟩ := by
  have index' : g.index 1 1 = some 3 := indexB
  rw [Syntax.step,Option.bind_some,index']; rfl

def closing : List (Request (User 1)) := [.challenge 0 3, .challenge 1 1,
 .deliver 0 3 1, .deliver 1 1 0, .update 0, .update 1,.compromise 0, .compromise 1]

theorem log : (Observe.run Observe.start requests).value.log = expected := by
  have start : requests = requests.take 5 ++ closing := by rfl
  rw [start,Observe.run_append]
  rw [← opening]
  simp only [closing,Observe.run,Observe.step,at_five.1,at_five.2,next6,next7,next8,next9,next10,next11]
  apply (Labeling.sameLog_iff _ _).mp
  decide +kernel

end Observe.Windows.Cross.Projection.Dyad

end Proofs.BeeKEM.Security.Live.Agreement
