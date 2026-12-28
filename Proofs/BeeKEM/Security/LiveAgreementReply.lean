module

public import Proofs.BeeKEM.Security.LiveAgreementMessages

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable (D : Data U Ω P n) (k : Nat) (ω : Ω) (g : Group U P)

def Ordinary (D : Data U Ω P n) (y : Sample U P) (k : Nat) (s : State U Ω P)
    (r : Request U) (z : State U Ω P) : Reply U P → Prop
  | .ready _ => False
  | .denied => z = s
  | .created u p => r = .create u [] ∧ s.group = none ∧
      p = D.initial s.seed u ∧ z = ⟨s.seed,some (D.create s.seed u)⟩
  | .published c e => Posted y z c e
  | .delivered i => ∃ u c x, r = .deliver u c x ∧ Delivered y k s z u c x i
  | .snapshot v => ∃ x, r = .compromise x ∧ z = s ∧ v = D.snapshot s k x

theorem issue (r : Request U) (a : Action U P) (src : D.supplied ω g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    let ans := (D.issue r ω g a src made).answer
    Extends (D.sample ans.state) y → Ordinary D y k ⟨ω,some g⟩ r ans.state ans.reply := by
  unfold Data.issue
  split
  · rename_i permit
    exact fun h ↦ posted ω a ((g.permitted_iff a).mp permit).1 h
  exact fun _ ↦ rfl

theorem transfer (u : U) (c : Nat) (x : U) (ok : Checks y) :
    let ans := (D.deliver ω g k u c x).answer
    Extends (D.sample ans.state) y →
      Ordinary D y k ⟨ω,some g⟩ (.deliver u c x) ans.state ans.reply := by
  unfold Data.deliver
  split
  · exact fun _ ↦ rfl
  · rename_i j idx
    split
    · rename_i ready
      exact fun h ↦ ⟨u,c,x,rfl,delivered ω idx ready h ok⟩
    exact fun _ ↦ rfl

theorem transition (s : State U Ω P) (r : Request U) (ok : Checks y) :
    let ans := (D.transition k s r).answer
    Extends (D.sample ans.state) y → Ordinary D y k s r ans.state ans.reply := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | create u xs =>
      cases xs
      · exact fun _ ↦ ⟨rfl,rfl,rfl,rfl⟩
      exact fun _ ↦ rfl
    | compromise u => exact fun _ ↦ ⟨u,rfl,rfl,rfl⟩
    | _ => exact fun _ ↦ rfl
  cases r with
  | compromise u => exact fun _ ↦ ⟨u,rfl,rfl,rfl⟩
  | create _ xs => cases xs <;> exact fun _ ↦ rfl
  | add u x => rw [Data.transition]; exact issue D k seed g _ _ _ _
  | remove u x => rw [Data.transition]; exact issue D k seed g _ _ _ _
  | update u => rw [Data.transition]; exact issue D k seed g _ _ _ _
  | deliver u c x => exact transfer D k seed g u c x ok
  | _ => exact fun _ ↦ rfl

end Proofs.BeeKEM.Security.Live.Agreement
