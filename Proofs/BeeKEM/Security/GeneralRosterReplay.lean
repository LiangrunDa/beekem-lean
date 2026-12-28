module

public import Proofs.BeeKEM.Security.GeneralRosterLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} {P : Suite} {g : DAG} {qs : List (Query U)}
  {c i : Nat} {s : View} {x : U}

def Event.author : Event U → U
  | .add a _ | .remove a _ | .update a => a

def eventAt (qs : List (Query U)) (i : Nat) : Option (Event U) :=
  ((events qs).find? (fun e ↦ decide (e.1 = i))).map Prod.snd

def first (g : DAG) (c : Nat) : Nat :=
  (g.atEvent c).min' (Finset.insert_nonempty ..)

def creator (g : DAG) (qs : List (Query U)) (c : Nat) : Option U :=
  (eventAt qs (first g c)).map Event.author

theorem first_mem (g : DAG) (c : Nat) : first g c ∈ g.atEvent c :=
  Finset.min'_mem _ _

theorem first_empty (g : DAG) (c : Nat) : g.past (first g c) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro j old
  exact (g.ranked old).not_ge ((g.atEvent c).min'_le j
    (g.event_closed c _ (first_mem g c) old))

variable [DecidableEq U] {y : Sample U P}

theorem Aligned.event (h : Aligned y g qs) (mem : i ∈ y.seen) :
    eventAt qs i = some (erase (y.ops i)) := by
  unfold eventAt
  cases found : (events qs).find? (fun e ↦ decide (e.1 = i)) with
  | none =>
    have used := (h.records i (h.positive i mem) _).mpr ⟨mem, rfl⟩
    exact (List.find?_eq_none.mp found _ used (by simp)).elim
  | some pair =>
    rcases pair with ⟨j, ev⟩
    have hits := List.find?_some found
    have eq : j = i := of_decide_eq_true (show decide (j = i) = true from hits)
    subst j
    have event := (h.records _ (h.positive i mem) ev).mp (List.mem_of_find?_eq_some found)
    exact congrArg some event.2.symm

theorem Aligned.creator (h : Aligned y g qs) (mem : c ∈ y.seen) :
    creator g qs c = some y.net.creator := by
  have graph := h.graph
  subst g
  have prior := y.net.dag.event_subset y.closed mem (first_mem y.net.dag c)
  rw [Roster.creator, h.event prior, Option.map_some]
  have ok := (y.honest _ prior).1
  rw [first_empty, Network.start] at ok
  have live : (Tree.createGroup y.net.creator y.net.initial).Member
      (erase (y.ops (first y.net.dag c))).author := by
    cases act : y.ops (first y.net.dag c) <;> rw [act] at ok
    · exact ok.1
    · exact ok.1
    · exact ok
  simpa [Tree.Member, Tree.key, Tree.createGroup] using live

abbrev Tags (U : Type) := U → Option Nat

def start (g : DAG) (qs : List (Query U)) (c : Nat) : Tags U :=
  fun x ↦ if creator g qs c = some x then some 0 else none

def push (qs : List (Query U)) (z : Tags U) (i : Nat) : Tags U :=
  fun x ↦ match eventAt qs i with
    | some (.add _ b) => if x = b ∧ z b = none then some (i+1) else z x
    | some (.remove _ b) => if x = b then none else z x
    | some (.update b) => if x = b ∧ z b ≠ none then some (i+1) else z x
    | none => z x

def deleted (qs : List (Query U)) (ids : List Nat) (x : U) : Bool :=
  ids.any fun i ↦ match eventAt qs i with
    | some (.remove _ b) => decide (x = b)
    | _ => false

def pass (qs : List (Query U)) (z : Tags U) (ids : List Nat) : Tags U :=
  ids.foldl (push qs) z

def batch (qs : List (Query U)) (z : Tags U) (ids : List Nat) : Tags U :=
  let after := pass qs z ids
  fun x ↦ if deleted qs ids x then none else after x

def replay (g : DAG) (qs : List (Query U)) (c : Nat) (s : View) : Tags U :=
  if hs : s.Nonempty then
    batch qs (replay g qs c (g.prior s)) (g.batch s).sort
  else start g qs c
termination_by s.card
decreasing_by exact Finset.card_lt_card (g.prior_lt hs)

def stamp (g : DAG) (qs : List (Query U)) (c : Nat) : Tags U :=
  replay g qs c (g.past c)

def active (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) : Bool :=
  (stamp g qs c x).isSome

def entry (qs : List (Query U)) : Nat → Option Nat
  | 0 => none
  | i+1 => match eventAt qs i with
    | some (.update _) => some i
    | _ => none

def source (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) : Option (Option Nat) :=
  (stamp g qs c x).map (entry qs)

theorem batch_one (qs : List (Query U)) (z : Tags U) (i : Nat) :
    batch qs z [i] = push qs z i := by
  funext x
  cases h : eventAt qs i with
  | none => simp [batch, pass, deleted, h]
  | some u =>
    cases u <;> simp [batch, pass, deleted, push, h]
    grind
theorem replay_event (g : DAG) (qs : List (Query U)) (c i : Nat) :
    replay g qs c (g.atEvent i) = push qs (replay g qs c (g.past i)) i := by
  have ne : (g.atEvent i).Nonempty := Finset.insert_nonempty ..
  rw [replay, dite_eq_left ne, g.prior_event, g.batch_event, Finset.sort_singleton, batch_one]

end Proofs.BeeKEM.Security.Live.Roster
