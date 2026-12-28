module

public import Proofs.BeeKEM.Security.PhaseRenewBranchTime
public import Proofs.BeeKEM.Security.PhaseOpeningRuleGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

namespace BranchRule

variable {R : Policy m} {pre post tail : List (Query (User m))}
  {c v : Nat} {r : Query (User m)}

open Roster

variable {g' : DAG}

private def network (g : DAG) : Network Unit Syntax.UnitSuite :=
  ⟨g,(),(),fun _ ↦ .remove () []⟩

theorem event_prefix (order : Serial 1 (pre ++ tail))
    (prev : Query.update x e ∈ pre) (pos : 0 < d) (le : d ≤ e) :
    eventAt (pre ++ tail) d = eventAt pre d := by
  obtain ⟨c,_,early,later⟩ := Passing.separate order
  have small : e ≤ c := early _ prev
  have zero : (Roster.events tail).find? (fun a ↦ decide (a.1 = d)) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨i,op⟩ h eq
    obtain rfl := of_decide_eq_true (show decide (i = d) = true from eq)
    obtain ⟨r,mem,tag⟩ := List.mem_filterMap.mp h
    have row : issued r = i := by
      cases r <;> simp [item,issued] at tag ⊢ <;> exact tag.1
    exact (later _ mem (pos.trans_eq row.symm)).not_ge (row.le.trans (le.trans small))
  have append : Roster.events (pre ++ tail) = Roster.events pre ++ Roster.events tail := List.filterMap_append
  rw [eventAt,eventAt,append,List.find?_append,zero]
  simp

theorem batch_eq {ids : List Nat}
    (same : ∀ j ∈ ids, eventAt pre j = eventAt qs j) (z : Tags (User m)) :
    batch pre z ids = batch qs z ids := by
  have pair : Roster.pass pre z ids = Roster.pass qs z ids ∧ deleted pre ids = deleted qs ids := by
    induction ids generalizing z with
    | nil => exact ⟨rfl,rfl⟩
    | cons a ids ih =>
      have old := same a List.mem_cons_self
      have pushEq : push pre z a = push qs z a := by unfold push; rw [old]
      have rest := ih (fun i hi ↦ same i (List.mem_cons_of_mem _ hi)) (push qs z a)
      constructor
      · rw [Roster.pass,Roster.pass,List.foldl_cons,List.foldl_cons,pushEq]
        exact rest.1
      funext x
      rw [deleted,deleted,List.any_cons,List.any_cons,old]
      exact congrArg (_ || ·) (congrFun rest.2 x)
  unfold batch
  rw [pair.1,pair.2]

theorem replay_eq (root : creator g pre e = creator g' qs e)
    (past : ∀ j ∈ s, g.past j = g'.past j)
    (same : ∀ j ∈ s, eventAt pre j = eventAt qs j) :
    Roster.replay g pre e s = Roster.replay g' qs e s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    conv_lhs => rw [Roster.replay]
    conv_rhs => rw [Roster.replay]
    split
    · rename_i yes
      have stable : Unchanged (network g') (network g) s := ⟨rfl,rfl,past,fun _ _ ↦ rfl⟩
      have pp : g.prior s = g'.prior s := stable.prior
      have bb : g.batch s = g'.batch s := stable.batch
      have sub := (g.prior_lt yes).1
      rw [ih _ (g.prior_lt yes) (fun j hj ↦ past j (sub hj))
        (fun j hj ↦ same j (sub hj)), pp, bb]
      exact batch_eq (fun j hj ↦ same j (g'.batch_sub s ((Finset.mem_sort _).mp hj))) _
    unfold Roster.start
    rw [root]

theorem active_eq (past : ∀ j ∈ g.atEvent e, g.past j = g'.past j)
    (same : ∀ j ∈ g.atEvent e, eventAt pre j = eventAt qs j) :
    active g pre e = active g' qs e := by
  have h := past e (Finset.mem_insert_self ..)
  have set : g.atEvent e = g'.atEvent e := by rw [DAG.atEvent,DAG.atEvent,h]
  have p : first g e = first g' e := by
    have equal (a b : View) (same : a = b) (ha : a.Nonempty) (hb : b.Nonempty) :
        a.min' ha = b.min' hb := by subst b; rfl
    exact equal _ _ set _ _
  have root : creator g pre e = creator g' qs e := by
    rw [creator,creator,same _ (first_mem g e),p]
  have ee := replay_eq (s := g.past e) root (fun j hj ↦ past j (Finset.mem_insert_of_mem hj))
    (fun j hj ↦ same j (Finset.mem_insert_of_mem hj))
  unfold Roster.active Roster.stamp
  rw [ee,h]

theorem active_prefix (order : Serial 1 (pre ++ tail)) (real : Timing.Actual g (pre ++ tail))
    (prev : Query.update x e ∈ pre) (pos : 0 < e) :
    active g (pre ++ tail) e = active g pre e := by
  refine active_eq (fun _ _ ↦ rfl) ?_
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | old
  · exact event_prefix order prev pos le_rfl
  exact event_prefix order prev (real.past _ pos ⟨x,List.mem_append_left _ prev⟩ j old)
    (g.ranked old).le

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
