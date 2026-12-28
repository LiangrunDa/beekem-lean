module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoFor

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

theorem SeesChanges.carries (vis : SeesChanges N v) (honest : N.Honest K ops all)
    (bound : v ⊆ all) (x : U) : Carries N x v :=
  (vis.for_user x).carries honest bound

theorem SeesChanges.current (vis : SeesChanges N (N.dag.atEvent i))
    (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all) (closed : N.dag.Closed all)
    {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ) (x : U) :
    Ancestor.Current N ops all i x :=
  (vis.for_user x).current honest sep closed hi sent

theorem update_author (honest : N.Honest K ops all) (hi : i ∈ all)
    (sent : N.msg i = .update u m ds) : (ops i).author = u := by
  rw [(honest _ hi).2] at sent
  cases ha : ops i <;> simp [ha,Action.send] at sent
  exact sent.1

theorem Authored.pair (auth : Authored N ops all)
    (honest : N.Honest K ops all) (two : Two U) : SeesChanges N all := by
  intro i hi u m ds sent j hj lt fixed critical
  have non := critical.structural
  obtain ⟨enabled,send⟩ := honest _ hj
  have other := auth.other _ hj
  apply auth.order _ hj _ hi lt
  rw [update_author honest hi sent]
  rw [send] at fixed
  rw [Network.isUpdate,send] at non
  cases he : ops j with
  | add a y k =>
    rw [he] at fixed enabled
    have ok : a ≠ y := by
      rintro rfl
      exact Option.ne_none_iff_exists'.mpr enabled.1 enabled.2
    exact two a u y ok fixed.1
  | remove a y =>
    rw [he] at fixed other
    exact two a u y other fixed.2
  | update => simp [he,Action.send] at non

theorem Authored.current (auth : Authored N ops all) (honest : N.Honest K ops all)
    (two : Two U) (sep : SeparatedKeys N ops all) (closed : N.dag.Closed all)
    {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ) (x : U) :
    Ancestor.Current N ops all i x :=
  ((auth.pair honest two).subset (N.dag.event_subset closed hi)).current honest sep closed hi sent x

end Proofs.BeeKEM.Security.Proximity
