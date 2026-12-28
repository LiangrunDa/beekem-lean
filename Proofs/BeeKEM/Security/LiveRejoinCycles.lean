module

public import Proofs.BeeKEM.Security.LiveRejoinStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave

variable {U : Type} {P : Suite}

open Live.Wave.Return (back removed restored excluded restored_key)

def cycle (a b : U) (e : Nat) : List (Request U) :=
  [.remove a b, .add a b, .deliver a (e+2) b]

def cycleLog (a b : U) (e : Nat) : List (Query U) :=
  [.remove a b e, .add a b (e+1), .deliver a (e+2) b]

def cycles (a b : U) (e : Nat) : Nat → List (Request U)
  | 0 => []
  | l+1 => cycles a b e l ++ cycle a b (e+2*l)

def cyclesLog (a b : U) (e : Nat) : Nat → List (Query U)
  | 0 => []
  | l+1 => cyclesLog a b e l ++ cycleLog a b (e+2*l)

variable {a b : U} {e l j : Nat}

theorem cycle_mem (a b : U) (e : Nat) (lt : j < l) :
    let i := e+2*j
    Query.remove a b i ∈ cyclesLog a b e l ∧ Query.add a b (i+1) ∈ cyclesLog a b e l ∧
    Query.deliver a (i+2) b ∈ cyclesLog a b e l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases last : j = l
    · subst j; simp [cyclesLog, cycleLog]
    · obtain ⟨ra, rb, rd⟩ := ih (by omega)
      exact ⟨List.mem_append_left _ ra, List.mem_append_left _ rb, List.mem_append_left _ rd⟩

variable [DecidableEq U] {g z : Public.Group U P} (I : Public.Inputs U P) (k : Nat)

structure Change (b : U) (pk : P.PK) (e : Nat) (g : Public.Group U P) : Prop where
  removed : e ∈ g.seen
  readded : e+1 ∈ g.seen
  recent : e ∈ g.net.dag.past (e+1)
  gone : (g.net.materialize (g.net.dag.atEvent e)).key b = none
  returned : (g.net.materialize (g.net.dag.atEvent (e+1))).key b = some pk

theorem Change.retained {pk : P.PK} (h : Change b pk e g)
    (later : Recovery.Trail g z) : Change b pk e z := by
  have same {i : Nat} (mem : i ∈ g.seen) :
      z.net.materialize (z.net.dag.atEvent i) = g.net.materialize (g.net.dag.atEvent i) := by
    have eq : z.net.dag.atEvent i = g.net.dag.atEvent i :=
      congrArg (insert i) (later.old.past _ mem)
    rw [eq, (later.old.restrict (g.net.dag.event_subset g.closed mem)).materialize]
  refine ⟨later.seen h.removed, later.seen h.readded, ?_, ?_, ?_⟩
  · rw [later.old.past _ h.readded]; exact h.recent
  · rw [same h.removed]; exact h.gone
  · rw [same h.readded]; exact h.returned

theorem next (a b : U) (g : Public.Group U P) : (back I a b g).rank = g.rank+2 := by
  have left : (removed a b g).rank = g.rank+1 := nextId_insert _
  have right : (restored I a b g).rank = (removed a b g).rank+1 := nextId_insert _
  exact right.trans (congrArg Nat.succ left)

theorem earlier (a b : U) (g : Public.Group U P) : Recovery.Trail g (back I a b g) :=
  let t : Recovery.Trail g (restored I a b g) :=
    (Recovery.Trail.publish a (Return.removeMsg a b g)).trans (Recovery.Trail.publish a (.add b (I.initial b)))
  ⟨t.seen, t.old⟩

namespace Duo

variable (h : Duo a b g)
include h

theorem cycle_trace : Run I k (some g, ∅) (cycle a b g.rank) (some (back I a b g), ∅)
    (cycleLog a b g.rank) := by
  have middle : (removed a b g).rank = g.rank+1 := nextId_insert _
  refine Run.cons (b := (some (removed a b g), ∅)) ?_ ?_
    (Run.cons (b := (some (restored I a b g), ∅)) ?_ ?_ (Run.one ?_ ?_))
  · rw [h.remove_step I k]
  · rw [h.remove_step I k]; rfl
  · rw [h.add_step I k]
  · rw [h.add_step I k]
    exact congrArg (Query.add a b) middle
  · rw [h.receive_step I k]
  · rw [h.receive_step I k]; rfl

theorem cycle_change : Change b (I.initial b) g.rank (back I a b g) := by
  let d := removed a b g
  let z := restored I a b g
  have middle : d.rank = g.rank+1 := nextId_insert _
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_, excluded I, ?_⟩
  · rw [← middle]; exact Finset.mem_insert_self _ _
  · change g.rank ∈ z.net.dag.past (g.rank+1)
    rw [← middle, show z.net.dag.past d.rank = d.seen from h.original I]
    exact Finset.mem_insert_self _ _
  · change (z.net.materialize (z.net.dag.atEvent (g.rank + 1))).key b = _
    rw [← middle, show z.net.dag.atEvent d.rank = z.inbox a from d.own_event a _]
    exact restored_key I a b g

theorem size :
    let z := back I a b g
    occupied (z.net.materialize z.seen) = occupied (g.net.materialize g.seen) + 1 := by
  let d := removed a b g
  let z := restored I a b g
  change occupied (z.net.materialize z.seen) = _
  rw [← show z.inbox a = z.seen from h.complete I]
  change occupied (z.tree a) = _
  rw [show z = d.publish a (.add b (I.initial b)) from rfl, Public.Group.own_new, Message.apply,
    occupied_add, show d = removed a b g from rfl, removed, Public.Group.own_new,
    Return.removeMsg, Message.apply, occupied_remove, h.current]

end Duo

def loop (a b : U) (g : Public.Group U P) : Nat → Public.Group U P
  | 0 => g
  | l+1 => back I a b (loop a b g l)

namespace loop

theorem rank (a b : U) (g : Public.Group U P) (l : Nat) :
    (loop I a b g l).rank = g.rank+2*l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [loop, next, ih]; omega

theorem trail (a b : U) (g : Public.Group U P) (l : Nat) : Recovery.Trail g (loop I a b g l) := by
  induction l with
  | zero => exact Recovery.Trail.refl _
  | succ l ih => exact ih.trans (earlier I a b _)

variable (h : Duo a b g)
include h

theorem ready (l : Nat) : Duo a b (loop I a b g l) := by
  induction l with
  | zero => exact h
  | succ _ ih => exact ih.again I

theorem size (l : Nat) :
    let z := loop I a b g l
    occupied (z.net.materialize z.seen) = occupied (g.net.materialize g.seen) + l := by
  induction l with
  | zero => rfl
  | succ l ih => exact ((ready I h l).size I).trans (congrArg Nat.succ ih)

theorem trace (l : Nat) :
    Run I k (some g, ∅) (cycles a b g.rank l) (some (loop I a b g l), ∅)
      (cyclesLog a b g.rank l) := by
  induction l with
  | zero => exact Run.nil _ _ _
  | succ l ih =>
    rw [cycles, cyclesLog, ← rank I a b g l]
    exact ih.append ((ready I h l).cycle_trace I k)

theorem changed (lt : j < l) : Change b (I.initial b) (g.rank+2*j) (loop I a b g l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases last : j = l
    · subst j
      rw [← rank I a b g l]
      exact (ready I h l).cycle_change I
    · exact (ih (by omega)).retained (earlier I a b _)

end loop

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
