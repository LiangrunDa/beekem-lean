module

public import Proofs.BeeKEM.Security.PhaseForget
public import Proofs.BeeKEM.Security.CostPredicate
public import Proofs.BeeKEM.Security.LiveDerivedTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

abbrev Answer (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)
abbrev Play (U : Type) (P : Suite) (n : Nat) := Strategy U (Answer U P n)
abbrev Player (U : Type) (P : Suite) (n : Nat) := Game.Player U (Answer U P n)

variable [DecidableEq U]

abbrev Seen (U : Type) (P : Suite) := Option (Public.Group U P)

def delivered (g : Public.Group U P) (x : U) (i : Nat) : Public.Group U P :=
  if hi : i ∈ g.seen then g.receive x i hi else g

def advance (g : Seen U P) (r : Request U) : Answer U P n → Seen U P
  | .inl (.created u pk) => some (.create u pk)
  | .inl (.published _ e) => g.map fun a ↦ a.publish e.author e.msg
  | .inl (.delivered i) =>
    match r with
    | .deliver _ _ x => g.map fun a ↦ delivered a x i
    | _ => g
  | _ => g

def issue (g : Seen U P) : Answer U P n → Nat
  | .inl (.published ..) => g.elim 0 Public.Group.rank
  | _ => 0

def record (g : Seen U P) (r : Request U) (a : Answer U P n) : Query U :=
  match r with
  | .create u _ => .create u 0
  | .add u x => .add u x (issue g a)
  | .remove u x => .remove u x (issue g a)
  | .update u => .update u (issue g a)
  | .challenge u c => .challenge u c ((g.bind fun t ↦ t.index u c).getD 0)
  | .reveal u c => .reveal u c
  | .deliver u c x => .deliver u c x
  | .compromise u => .compromise u (g.elim ∅ fun t ↦ t.inbox u)

variable (I : Public.Inputs U P) (k : Nat) (g : Seen U P)

theorem issue_group (g : Public.Group U P) (u : U) (m : Message U P) :
    let b := g.issue u m
    advance (n := n) (some g) (.update u) (.inl b.reply) = b.state := by
  simp [advance, Public.Group.issue, Public.Group.entry, Public.Group.publish, Public.Group.network]

theorem advance_group (r : Request U) :
    let b := I.process k g r
    advance (n := n) g r (.inl b.reply) = b.state := by
  cases g with
  | none =>
    cases r with
    | create _ xs => cases xs <;> rfl
    | _ => rfl
  | some group =>
    cases r with
    | create _ xs => cases xs <;> rfl
    | deliver u c x =>
      simp only [Public.Inputs.process, Public.Group.deliver]
      split
      · rfl
      · split
        · split
          · simp [advance, delivered, ‹_ ∈ group.seen›]
          · rfl
        · rfl
    | update u | remove u _ | add u _ =>
      simp only [Public.Inputs.process]
      split
      · exact issue_group (n := n) _ _ _
      · rfl
    | _ => rfl

theorem record_group (r : Request U) (s : Finset (U × Nat))
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool) (j : Nat) :
    let a := I.plain k (g,s) r
    record g r (Public.responseAt out t w j r a) = r.record a := by
  cases g with
  | none =>
    cases r with
    | create _ xs => cases xs <;> rfl
    | _ => rfl
  | some group =>
    cases r with
    | create _ xs => cases xs <;> rfl
    | update _ | remove _ _ | add _ _ =>
      simp only [Public.Inputs.plain, Public.Inputs.process]
      split <;> rfl
    | _ => rfl

theorem advance_eq (r : Request U) (s : Finset (U × Nat))
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool) (j : Nat) :
    let a := I.plain k (g,s) r
    advance g r (Public.responseAt out t w j r a) = a.state.1 := by
  cases r with
  | challenge u c | reveal u c => rfl
  | _ => exact advance_group (n := n) _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase
