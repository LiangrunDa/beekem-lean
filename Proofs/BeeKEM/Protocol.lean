module

public import Proofs.BeeKEM.Shape

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite}

inductive Action (U : Type) (P : Suite) where
  | add (byUser target : U) (pk : P.PK)
  | remove (byUser target : U)
  | update (byUser : U) (tape : Tape P)

inductive Message (U : Type) (P : Suite) where
  | add (target : U) (pk : P.PK)
  | remove (target : U) (retired : List P.PK)
  | update (author : U) (path : Patch P) (retired : List P.PK)

def Action.author : Action U P → U
  | .add u _ _ | .remove u _ | .update u _ => u

def Message.fresh : Message U P → Option (U × P.PK)
  | .add x p => some (x, p)
  | .remove .. => none
  | .update x m _ => some (x, m.personal)

variable [DecidableEq U]

def Tree.direct (x : U) : Tree U P → List P.PK
  | .leaf u p => if x = u then [p] else []
  | .node a b w =>
    w.map Version.pk ++ (if a.key x = none then b.direct x else a.direct x)
  | _ => []

def Message.apply (t : Tree U P) : Message U P → Tree U P
  | .add x p => t.addMember x p
  | .remove x _ => t.removeMember x
  | .update x m _ => t.install x m

def processMessage (t : Tree U P) (m : Message U P) (x : U) (s : P.SK) :
    Tree U P × Option P.SK :=
  let t' := m.apply t
  (t', t'.decryptSecret x s)

namespace Action

def Enabled (t : Tree U P) : Action U P → Prop
  | .add u x _ => t.Member u ∧ t.key x = none
  | .remove u x => t.Member u ∧ t.Member x
  | .update u _ => t.Member u

def send (K : Keys P) (t : Tree U P) : Action U P → Message U P
  | .add _ x p => .add x p
  | .remove _ x => .remove x (t.direct x)
  | .update u τ => .update u (t.plan K u τ).path (t.direct u)

def next (K : Keys P) (t : Tree U P) : Action U P → Tree U P
  | .add _ x p => t.addMember x p
  | .remove _ x => t.removeMember x
  | .update u τ => t.update K u τ

def output (K : Keys P) (t : Tree U P) : Action U P → Option P.SK
  | .update _ τ => some (K.sk (τ.key t.depth))
  | _ => none

def checks (K : Keys P) (t : Tree U P) : Action U P → List (Trial P)
  | .update u τ => (t.plan K u τ).checks
  | _ => []

def Ok (K : Keys P) (t : Tree U P) (a : Action U P) : Prop :=
  ∀ e ∈ a.checks K t, e.ok

def Removes (x : U) : Action U P → Prop
  | .remove _ y => x = y
  | _ => False

def Adds (x : U) : Action U P → Prop
  | .add _ y _ => x = y
  | _ => False

variable {K : Keys P} {a : Action U P} {t : Tree U P}

theorem apply_send (K : Keys P) (t : Tree U P) (a : Action U P) :
    (a.send K t).apply t = a.next K t := by
  cases a <;> rfl

theorem next_wellFormed (ht : t.WellFormed K) (ha : a.Enabled t) (ok : a.Ok K t) :
    (a.next K t).WellFormed K := by
  cases a with
  | add => exact ht.add ha.2 _
  | remove => exact ht.remove _
  | update => exact ht.rotate ha ok

theorem secret_next (ha : a.Enabled t) : (a.next K t).secret K = a.output K t := by
  cases a with
  | add => simp [next, Tree.secret, Tree.root_add, output]
  | remove => simp [next, Tree.secret, Tree.root_remove ha.2, output]
  | update => simp [next, Tree.secret, Tree.root_update ha, output]

theorem membership (ha : a.Enabled t) (x : U) :
    (a.next K t).Member x ↔ (t.Member x ∨ a.Adds x) ∧ ¬ a.Removes x := by
  cases a with
  | add u y q =>
    by_cases h : x = y <;> simp [Tree.Member, next, Tree.key_add _ _ _ _ ha.2, Adds, Removes, h]
  | remove u y =>
    by_cases h : x = y <;> simp [Tree.Member, next, Tree.key_remove, Adds, Removes, h]
  | update u τ =>
    by_cases h : x = u
    · subst x
      simp [Tree.Member, next, Tree.key_update ha, Adds, Removes]
      exact ha
    · simp [Tree.Member, next, Tree.key_update ha, Adds, Removes, h]

theorem key_other (ha : a.Enabled t) {x : U} {p : P.PK} (hx : t.key x = some p)
    (other : x ≠ a.author) (stay : ¬ a.Removes x) : (a.next K t).key x = some p := by
  cases a with
  | add u y q =>
    have ne : x ≠ y := by rintro rfl; rw [ha.2] at hx; contradiction
    simp [next, Tree.key_add _ _ _ _ ha.2, ne, hx]
  | remove => simp [Removes] at stay; simp [next, Tree.key_remove, stay, hx]
  | update => simp [author] at other; simp [next, Tree.key_update ha, other, hx]

theorem process_correct (ht : t.WellFormed K) (ha : a.Enabled t) (ok : a.Ok K t)
    {x : U} {p : P.PK} (hx : t.key x = some p) (other : x ≠ a.author) :
    processMessage t (a.send K t) x (K.sk p) = (a.next K t, a.output K t) := by
  unfold processMessage
  rw [apply_send]
  by_cases stay : a.Removes x
  · cases a with
    | remove u y =>
      simp [next, output, Tree.decryptSecret, Tree.root_remove ha.2]
    | _ => contradiction
  · rw [← secret_next ha (K := K)]
    exact Prod.ext rfl (Tree.decrypt_correct (next_wellFormed ht ha ok).valid
      (key_other ha hx other stay))

end Action
end Proofs.BeeKEM
