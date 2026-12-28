module

public import Proofs.BeeKEMVariants.D1.Tables.RosterSingle

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {a : Item M} {e : Variants.C1.Event (Fin M)}

namespace Edit

def Compatible (old : Fin M → Option Nat) : Edit M → Prop
  | .keep => True
  | .drop k => old (user k) = some (stamp k)
  | .add k => old (user k) = none

def renew (old : Fin M → Option Nat) : Edit M → Fin M → Option Nat
  | .keep => old
  | .drop k => Function.update old (user k) none
  | .add k => Function.update old (user k) (some (stamp k))

theorem renew_at {edit : Edit M} (ok : Compatible (binding g s) edit)
    (y : Fin M) (j : Nat) :
    renew (binding g s) edit y = some j ↔ key j y ∈ edit.apply (rows g s) := by
  cases edit with
  | keep => exact binding_at j
  | drop k =>
    change binding g s (user k) = some (stamp k) at ok
    rw [renew,apply,(HotRoster.sorted g s).nodup.mem_erase_iff,
      ne_comm (a := key j y),Ne,key_eq_iff,← binding_at]
    by_cases same : y = user k
    · subst y
      simp [ok,eq_comm]
    rw [Function.update_of_ne same]
    simp [Ne.symm same]
  | add k =>
    change binding g s (user k) = none at ok
    rw [renew,apply,List.mem_orderedInsert,eq_comm (a := key j y),key_eq_iff,← binding_at]
    by_cases same : y = user k
    · subst y
      simp [ok,eq_comm]
    rw [Function.update_of_ne same]
    simp [Ne.symm same]

end Edit

theorem compatible (idx : Range.Index) (old : Fin M → Option Nat) (ds : Fin M → Nat)
    (a : Item M) : Edit.Compatible old (plan idx old ds a) := by
  unfold plan
  cases a.event with
  | join x =>
    change Edit.Compatible old (Edit.activate old x a.tag (accept idx ds a))
    unfold Edit.activate
    split
    · rename_i eq
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at eq
      exact eq.2
    trivial
  | remove y x =>
    change Edit.Compatible old (Edit.remove old x)
    unfold Edit.remove
    cases eq : old x with
    | some t => exact eq
    | none => trivial
  | _ => trivial

theorem Result.reverse (result : Result g s idx a h t)
    (full : kept idx (rows g s) a = (rows g s,0)) :
    (plan idx (binding g s) (drops g s) a).renew (binding g s) = binding h t := by
  funext y
  have eq := result.keys
  rw [step,full] at eq
  have test (j : Nat) :
      (plan idx (binding g s) (drops g s) a).renew (binding g s) y = some j ↔
      binding h t y = some j := by
    rw [Edit.renew_at (compatible ..),binding_at,← eq]
  cases hit : binding h t y with
  | some j => exact (test j).mpr hit
  | none =>
    cases ev : (plan idx (binding g s) (drops g s) a).renew (binding g s) y with
    | none => rfl
    | some j =>
      have impossible := (test j).mp ev
      rw [hit] at impossible
      contradiction

def shift (idx : Range.Index) (a : Item M) (x : Fin M) (t : Nat) :=
  if a.event.structural then
    if Boundary.target a.event = some x ∨ a.past < t then idx.n+1 else t
  else t

theorem shift_value (rep : Range.Index.Represents g.dag g.event s idx)
    (hc : g.dag.Closed s) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (x : Fin M) :
    shift idx (incoming g i) x (tau g.dag g.event s x) =
      tau g.dag g.event (insert i s) x := by
  rw [shift,rep.count,tau_insert hc hi ready]
  rfl

theorem shift_issue (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    shift idx (localItem g e) e.author (tau g.dag g.event (g.inbox e.author) e.author) =
      tau (g.publish e).dag (g.publish e).event (Roster.post g e) e.author := by
  have sub := g.sub e.author
  have ext := g.publish_extends e
  have hi : g.rank ∉ g.inbox e.author := fun h ↦ g.fresh (sub h)
  rw [← sent,← tau_stable ext sub,Roster.post,DAG.atEvent,History.publish_past]
  exact shift_value (rep.stable ext sub) (ext.closed sub (g.localClosed _))
    hi (History.publish_past g e).le _

theorem rekey_one (ls : Fin M → Nat) (a : Item M) :
    rekey ls a = match a.event.row with
      | none => ls
      | some y => Function.update ls y a.slot := by
  funext y
  cases hit : a.event.row with
  | none => simp [rekey,hit]
  | some z =>
    by_cases eq : y = z
    · simp [rekey,hit,eq]
    simp [rekey,hit,Ne.symm eq,Function.update_of_ne eq]

theorem recount_one (ds : Fin M → Nat) (a : Item M) :
    recount ds a = match Boundary.target a.event with
      | none => ds
      | some y => Function.update ds y (ds y+1) := by
  funext y
  cases hit : Boundary.target a.event with
  | none => simp [recount,hit]
  | some z =>
    by_cases eq : y = z
    · simp [recount,hit,eq]
    simp [recount,hit,Ne.symm eq,Function.update_of_ne eq]

end BeeKEMVariants.Dynamic.HotRoster
