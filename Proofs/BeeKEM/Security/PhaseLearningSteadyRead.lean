module

public import Proofs.BeeKEM.Security.PhaseLearningSteady
public import Proofs.BeeKEM.Security.CommonPackSyntaxStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide.Select.Common.Pack

namespace Journal

variable {U : Type}

def command : Query U → Request U
  | .create u _ => .create u []
  | .add u x _ => .add u x
  | .remove u x _ => .remove u x
  | .update u _ => .update u
  | .challenge u c _ => .challenge u c
  | .compromise u _ => .compromise u
  | .reveal u c => .reveal u c
  | .deliver u c x => .deliver u c x

def boot : Query U → Syntax.State U
  | .update u _ | .add u _ _ | .remove u _ _ => some (Public.Group.create u ())
  | _ => none

def trim (s : Syntax.State U) : Syntax.State U :=
  if 1 < Public.boundary s then s else none

def Canonical (s : Syntax.State U) : Prop :=
  1 < Public.boundary s ∨ s = none ∨ ∃ u, s = some (Public.Group.create u ())

variable [DecidableEq U]

def read (s : Syntax.State U) (z : Query U) : Syntax.State U :=
  match s with
  | none => if 0 < issued z then (Syntax.step (boot z) (command z)).state else none
  | some g => (Syntax.step (some g) (command z)).state

def decode (pre : List (Query U)) : DAG :=
  Syntax.dag (pre.foldl read none)

theorem same (r : Request U) (g : Public.Group U Syntax.UnitSuite) (a : Syntax.Answer U) :
    (Syntax.step (some g) (command (r.record a))).state = (Syntax.step (some g) r).state := by
  cases r with
  | create _ xs => cases xs <;> rfl
  | _ => rfl

theorem author (u a : U)
    (ok : (((Public.Group.create (P := Syntax.UnitSuite) u ()).tree a).key a).isSome = true) :
    a = u := by
  change ((((Public.Group.create (P := Syntax.UnitSuite) u ()).net.materialize ∅).key a).isSome
    = true) at ok
  rw [Network.start] at ok
  by_contra diff
  simp [Tree.key,Tree.createGroup,Public.Group.create,diff] at ok

theorem no_delivery (u a x : U) (c : Nat) :
    ((Public.Group.create (P := Syntax.UnitSuite) u ()).deliver a c x).state =
      some (Public.Group.create u ()) := by
  let g := Public.Group.create (P := Syntax.UnitSuite) u ()
  have none : g.index a c = none := by
    rw [Public.Group.index]
    split
    · simp [Public.Group.sent,g,Public.Group.create]
    rfl
  change (g.deliver a c x).state = some g
  rw [Public.Group.deliver,none]
  rfl

theorem start (u : U) (r : Request U) :
    let s : Syntax.State U := some (Public.Group.create u ())
    let a := Syntax.step s r
    (a.state = s ∧ issued (r.record a) = 0) ∨
      (1 < Public.boundary a.state ∧ 0 < issued (r.record a) ∧ boot (r.record a) = s) := by
  cases r with
  | add a x | remove a x | update a =>
    simp only [Syntax.step,Syntax.ordinary,Request.record,issued,boot]
    split
    · rename_i hit
      try simp only [Bool.and_eq_true] at hit
      have own : a = u := author u a (by first | exact hit | exact hit.1 | exact hit.1.1)
      subst a
      exact .inr ⟨by rw [Syntax.result,Public.Group.issue_rank]; exact Nat.lt_succ_self _,
        Nat.zero_lt_one,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  | deliver a c x => exact .inl ⟨no_delivery _ _ _ _,rfl⟩
  | create _ xs => cases xs <;> exact .inl ⟨rfl,rfl⟩
  | _ => exact .inl ⟨rfl,rfl⟩

theorem next {s : Syntax.State U} (ok : Canonical s) (r : Request U)
    (grow : Public.boundary s ≤ Public.boundary (Syntax.step s r).state) :
    let a := Syntax.step s r
    Canonical a.state ∧ read (trim s) (r.record a) = trim a.state := by
  rcases ok with hot | bare | ⟨u,initial⟩
  · refine ⟨.inl (hot.trans_le grow),?_⟩
    rw [trim,ite_eq_left hot,trim,ite_eq_left (hot.trans_le grow)]
    cases s with
    | none => exact (Nat.lt_irrefl 1 hot).elim
    | some g => exact same r g _
  · subst s
    have empty : Canonical (none : Syntax.State U) := .inr (.inl rfl)
    cases r with
    | create u xs =>
      cases xs with
      | nil => exact ⟨.inr (.inr ⟨u,rfl⟩),rfl⟩
      | cons => exact ⟨empty,rfl⟩
    | _ => exact ⟨empty,rfl⟩
  subst s
  dsimp only
  have setup : trim (some (Public.Group.create u ())) = none := rfl
  rcases start u r with ⟨idle,zero⟩ | ⟨hot,pos,who⟩
  · rw [idle,setup,read,ite_eq_right (not_lt_of_ge zero.le)]
    exact ⟨.inr (.inr ⟨u,rfl⟩),rfl⟩
  rw [setup,read,ite_eq_left pos,who,same,trim,ite_eq_left hot]
  exact ⟨.inl hot,rfl⟩

end Journal

end Proofs.BeeKEM.Security.Live.Phase.Learning
