module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitGrant

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

theorem pending_stable (ext : g.Extends h) (sub : s ⊆ g.seen) (closed : g.dag.Closed s)
    (x : U) :
    Policy.pending h.dag h.event s x = Policy.pending g.dag g.event s x := by
  rw [Bool.eq_iff_iff, Policy.pending, Policy.pending, decide_eq_true_eq, decide_eq_true_eq]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have mem := sub hi
  have past := g.closed i mem
  simp only [Policy.live, Bool.and_eq_true, Bool.not_eq_true', Policy.active_iff,
    Policy.inactive_iff, fresh_iff (closed i hi), fresh_iff (ext.closed sub closed i hi),
    ext.past i mem, ext.event i mem, ext.active sub, ext.active past,
    saved_stable ext sub, saved_stable ext past]

theorem pending_clear (inside : Active g.dag g.event s x) :
    Policy.pending g.dag g.event s x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,ok⟩ := Policy.pending_iff.mp h
  exact ok.waiting inside

def merged (g : History U) (x : U) (i : Nat) := g.inbox x ∪ g.dag.atEvent i

def nextPending (x : U) (e : Event U) (inside : Bool) :=
  !inside && Policy.invited x e

theorem pending_drop (out : i ∉ g.inbox x) (gone : Policy.removed x (g.event i) = true) :
    Policy.pending g.dag g.event (merged g x i) x = false := by
  apply Policy.spent (j := i)
    (Finset.mem_union_right _ (Finset.mem_insert_self ..)) (.inr (Policy.removed_iff.mp gone))
  intro j hj early
  rcases Finset.mem_union.mp hj with old | inc
  · exact out (g.localClosed x j old early)
  rcases Finset.mem_insert.mp inc with rfl | prev
  · exact g.dag.not_past _ early
  exact g.dag.not_past _ (g.dag.trans prev early)

theorem pending_receive (ready : Policy.ready g.dag g.event g.seen g.inbox i x = true) :
    nextPending x (g.event i) (Policy.active g.dag g.event (merged g x i) x) =
      Policy.pending g.dag g.event (merged g x i) x := by
  cases act : Policy.active g.dag g.event (merged g x i) x with
  | true => exact (pending_clear (Policy.active_iff.mp act)).symm
  | false =>
    have out := Policy.ready_new ready
    unfold merged at act
    simp only [Policy.ready, Bool.and_eq_true, Bool.or_eq_true, act, Bool.false_eq_true,
      false_and, false_or] at ready
    rcases ready.2.2 with live | ⟨⟨gone,_⟩,_⟩
    · have ok := Policy.live_iff.mp live
      rw [merged, Policy.pending_iff.mpr ⟨i, ok⟩, nextPending, Policy.invited_iff.mpr ok.grant]
      rfl
    rw [pending_drop out gone]
    obtain ⟨u,ev⟩ := Policy.removed_iff.mp gone
    rw [ev]
    rfl

theorem empty_active (empty : g.seen = ∅) (a x : U) :
    Policy.active g.dag g.event (g.inbox a) x = false := by
  apply Policy.inactive_iff.mpr
  intro act
  obtain ⟨j,mem⟩ := active_rows act
  exact Finset.notMem_empty j (empty ▸ g.sub a (Finset.mem_filter.mp mem).1)

theorem empty_pending (empty : g.seen = ∅) (x : U) :
    Policy.pending g.dag g.event (g.inbox x) x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,auth⟩ := Policy.pending_iff.mp h
  exact Finset.notMem_empty j (empty ▸ g.sub x auth.known)

theorem first_event (ok : Roster.Permit g creator r e) (empty : g.seen = ∅) :
    e = .join creator := by
  cases r with
  | update x =>
    simp only [Roster.Permit, Policy.publish, empty_active empty, empty_pending empty,
      Bool.false_eq_true, ite_false, Bool.or_false, decide_eq_true_eq, empty, true_and] at ok
    split at ok
    · rename_i eq
      exact (Option.some.inj ok).symm.trans (congrArg Event.join eq.symm)
    contradiction
  | add a x | remove a x =>
    simp [Roster.Permit, Policy.publish, Policy.canGrant, Policy.canRemove, empty_active empty] at ok
  | _ => cases ok

def startRight (owner : Option U) (seen : View) (a : U) :=
  decide (seen = ∅ ∧ owner = some a)

end Proofs.BeeKEM.Variants.C1.Permit
