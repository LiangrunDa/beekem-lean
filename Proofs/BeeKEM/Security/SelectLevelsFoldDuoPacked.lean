module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoSplice

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

def Packed : Tree U P → Prop
  | .node a c _ => Packed a ∧ Packed c ∧
      (a.space = true → c.space = true → ∀ z, a.key z = none)
  | _ => True

namespace Packed

theorem create (z : U) (q : P.PK) : Packed (Tree.createGroup z q) :=
  ⟨trivial,trivial,by simp [Tree.space]⟩

theorem vacant (d : Nat) : Packed (Tree.vacant (U := U) (P := P) d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih,ih,fun _ _ z ↦ Tree.key_vacant d z⟩

theorem grow (h : Packed t) : Packed t.grow := by
  rw [Tree.grow]
  split
  · exact h
  · rename_i full
    exact ⟨h,vacant _,fun he ↦ (full he).elim⟩

theorem fill (h : Packed t) (x : U) (p : P.PK) : Packed (t.fill x p) := by
  induction t with
  | node a c w ia ic =>
    rw [Tree.fill]
    split_ifs with right left
    · exact ⟨h.1,ic h.2.1,fun sa _ ↦ h.2.2 sa right⟩
    · exact ⟨ia h.1,h.2.1,fun _ sc ↦ (right sc).elim⟩
    · exact h
  | _ => trivial

theorem add (h : Packed t) (x : U) (p : P.PK) : Packed (t.addMember x p) :=
  (h.grow.fill x p).grow

theorem remove (h : Packed t) (x : U) : Packed (t.removeMember x) := by
  induction t with
  | node a c w ia ic =>
    rw [Tree.removeMember]
    split
    · exact h
    · refine ⟨ia h.1,ic h.2.1,?_⟩
      rw [space_remove,space_remove]
      intro sa sc z
      simp [Tree.key_remove,h.2.2 sa sc z]
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | _ => trivial

theorem erase (p : P.PK) (t : Tree U P) : Packed (skeleton p t) ↔ Packed t := by
  induction t with
  | node a c w ia ic =>
    simp only [skeleton,Packed,ia,ic,skeleton.space,skeleton.key_none]
  | _ => exact Iff.rfl

theorem one (h : Packed t) (msg : Message U P) : Packed (Batch.applyOne t msg) := by
  cases msg with
  | add =>
    rw [Batch.applyOne]
    split
    · exact h.add _ _
    · exact h
  | remove => exact h.remove _
  | update z a e =>
    rw [Batch.applyOne,← erase a.personal,skeleton.splice,erase]
    exact h

theorem pass (h : Packed t) (ms : List (Message U P)) : Packed (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact h
  | cons a ms ih => exact ih (h.one a)

theorem reblank (h : Packed t) (xs : List U) : Packed (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.remove x)

theorem merge (h : Packed t) (k : P.PK) (ms : List (Message U P)) :
    Packed (Batch.merge t ms) := by
  have last {b : Tree U P} (hb : Packed b) : Packed (Batch.finish b) := by
    match b with
    | .leaf .. => exact create _ _
    | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact hb
  apply last
  apply reblank
  rw [← erase k,skeleton.reorder,erase]
  exact h.pass ms

theorem materialize {K : Keys P} {ops : Nat → Action U P}
    (honest : N.Honest K ops all) (sub : s ⊆ all) : Packed (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have prev := ih _ (N.dag.prior_lt hs) ((N.dag.prior_lt hs).1.trans sub)
      rw [Network.materialize,dite_eq_left hs]
      dsimp only
      split
      · rename_i he
        have eq : N.dag.prior s = N.dag.past (s.max' hs) :=
          (congrArg N.dag.prior he).trans (N.dag.prior_event _)
        rw [eq] at prev ⊢
        obtain ⟨enabled,sent⟩ := honest _ (sub (s.max'_mem hs))
        rw [sent,Action.apply_send,← Action.applyOne_send (materialize_fits _ _).perfect enabled]
        exact prev.one _
      · exact prev.merge N.initial _
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Network.start]
    exact create _ _

end Packed

end Proofs.BeeKEM.Security.Proximity
