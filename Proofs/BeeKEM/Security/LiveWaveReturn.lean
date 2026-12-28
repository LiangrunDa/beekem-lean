module

public import Proofs.BeeKEM.Security.LiveWaveRoomStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U : Type} {P : Suite} [DecidableEq U]

namespace Public.Group

variable (g : Group U P) (a : U) (msg : Message U P)

theorem own_event : (g.publish a msg).net.dag.atEvent g.rank = (g.publish a msg).inbox a := by
  have past : (g.publish a msg).net.dag.past g.rank = g.inbox a := parents_new _ _ _
  change insert g.rank _ = g.advance a a
  rw [past, advance, ite_eq_left rfl]

theorem own_new : (g.publish a msg).tree a = msg.apply (g.tree a) := by
  have past : (g.publish a msg).net.dag.past g.rank = g.inbox a := parents_new _ _ _
  have earlier : (g.publish a msg).net.materialize (g.inbox a) = g.tree a :=
    ((g.unchanged a msg).restrict (g.sub a)).materialize
  have now : (g.publish a msg).net.msg g.rank = msg := ite_eq_left rfl
  rw [tree, ← own_event, Network.at_event, past, now, earlier]

theorem own_all (synced : g.inbox a = g.seen) :
    (g.publish a msg).inbox a = (g.publish a msg).seen := by
  change g.advance a a = insert g.rank g.seen
  rw [advance, ite_eq_left rfl, synced]

end Public.Group

namespace Wave.Return

variable (I : Public.Inputs U P) (a x : U) (g : Public.Group U P)

def removeMsg := Message.remove x ((g.tree a).direct x)
def removed := g.publish a (removeMsg a x g)
def restored := (removed a x g).publish a (.add x (I.initial x))
theorem present : (removed a x g).rank ∈ (restored I a x g).seen := Finset.mem_insert_self _ _
def back := (restored I a x g).receive x (removed a x g).rank (present I a x g)

theorem removed_key (z : U) : ((removed a x g).tree a).key z =
    if z = x then none else (g.tree a).key z := by
  rw [removed, Public.Group.own_new, removeMsg, Message.apply, Tree.key_remove]

theorem restored_key : ((restored I a x g).tree a).key x = some (I.initial x) := by
  have gone : ((removed a x g).tree a).key x = none := by rw [removed_key, ite_eq_left rfl]
  rw [restored, Public.Group.own_new, Message.apply, Tree.key_add _ _ _ _ gone, ite_eq_left rfl]

variable {a x g} {xs : List U} (joined : Joined a xs g) (mem : x ∈ xs) (ne : x ≠ a)
include joined

theorem synced : (removed a x g).inbox a = (removed a x g).seen :=
  g.own_all a _ joined.creator

theorem complete : (restored I a x g).inbox a = (restored I a x g).seen :=
  (removed a x g).own_all a _ (synced joined)

theorem original : (restored I a x g).net.dag.past (removed a x g).rank =
    (removed a x g).seen :=
  (show (restored I a x g).net.dag.past (removed a x g).rank = (removed a x g).inbox a from
    parents_new _ _ _).trans (synced joined)

omit joined in
theorem excluded :
    ((restored I a x g).net.materialize
      ((restored I a x g).net.dag.atEvent g.rank)).key x = none := by
  let d := removed a x g
  let b := restored I a x g
  have prior : d.net.dag.atEvent g.rank = d.inbox a := g.own_event a _
  have seen : g.rank ∈ d.seen := Finset.mem_insert_self _ _
  have stable : Unchanged d.net b.net d.seen := d.unchanged a _
  have eq : b.net.dag.atEvent g.rank = d.inbox a :=
    (congrArg (insert g.rank) (stable.past _ seen)).trans prior
  change (b.net.materialize _).key x = _
  rw [eq, (stable.restrict (d.sub a)).materialize]
  change (d.tree a).key x = _
  rw [show d = removed a x g from rfl, removed_key, ite_eq_left rfl]

theorem merged : (restored I a x g).merge x (removed a x g).rank x = (restored I a x g).seen := by
  let b := restored I a x g
  have all : b.net.dag.atEvent (removed a x g).rank = b.seen :=
    ((removed a x g).own_event a _).trans (complete I joined)
  rw [Public.Group.merge, ite_eq_left rfl, all, Finset.union_eq_right.mpr (b.sub x)]

theorem back_key : ((back I a x g).tree x).key x = some (I.initial x) := by
  have view : (back I a x g).inbox x = (restored I a x g).inbox a :=
    (merged I joined).trans (complete I joined).symm
  rw [Public.Group.tree, view]
  exact restored_key _ _ _ _

include mem ne

theorem pending : (restored I a x g).inbox x = g.seen := by
  have a₁ : (removed a x g).inbox x = g.inbox x := ite_eq_right ne
  have a₂ : (restored I a x g).inbox x = (removed a x g).inbox x := ite_eq_right ne
  exact a₂.trans (a₁.trans (joined.sync _ (List.mem_cons_of_mem _ mem)))

theorem invited : (restored I a x g).invited x (removed a x g).rank = true := by
  have now : (restored I a x g).net.msg (removed a x g).rank = .add x (I.initial x) :=
    ite_eq_left rfl
  rw [Public.Group.invited, now, Bool.and_eq_true]
  refine ⟨decide_eq_true rfl, decide_eq_true ?_⟩
  intro i hi prior
  rw [original I joined] at hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw [excluded I] at prior
    contradiction
  · rw [pending I joined mem ne]
    exact hi

theorem ready : (restored I a x g).ready x (removed a x g).rank = true := by
  have fresh : (removed a x g).rank ∉ g.seen :=
    fun hi ↦ nextId_fresh _ (Finset.mem_insert_of_mem hi)
  have key : ((restored I a x g).net.materialize (restored I a x g).seen).key x =
      some (I.initial x) := by
    rw [← complete I joined]
    exact restored_key _ _ _ _
  rw [Public.Group.ready, merged I joined, pending I joined mem ne, invited I joined mem ne, key]
  simp [fresh]

end Wave.Return
end Proofs.BeeKEM.Security.Live
