module

public import Proofs.BeeKEM.Security.LiveMultiAlign

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

variable {U : Type} {P : Suite} {n k q : Nat}

def boundary (s : Option (Group U P)) : Nat := s.elim 1 Group.rank

variable [DecidableEq U] {roots other : Root U P → Prop}

theorem Group.issue_rank (g : Group U P) (u : U) (msg : Message U P) :
    boundary (g.issue u msg).state = g.rank + 1 := nextId_insert _

theorem Group.deliver_rank (g : Group U P) (u : U) (c : Nat) (x : U) :
    boundary (g.deliver u c x).state = g.rank := by
  unfold Group.deliver
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem Admits.mono {s : Option (Group U P)} {r : Request U} (h : Admits roots s r)
    (le : ∀ p, roots p → other p) : Admits other s r := by
  cases r with
  | update u =>
    cases s with
    | none => trivial
    | some g => exact fun ok ↦ le _ (h ok)
  | _ => cases s <;> exact h

theorem Admits.bounded {s : Option (Group U P)} {r : Request U} (h : Admits roots s r)
    (room : boundary s ≤ q) : Admits (fun p ↦ roots p ∧ p.op ≤ q) s r := by
  cases r with
  | update u =>
    cases s with
    | none => trivial
    | some g => exact fun ok ↦ ⟨h ok, room⟩
  | _ => cases s <;> exact h

namespace Inputs

theorem process_growth (I : Inputs U P) (k : Nat) (s : Option (Group U P)) (r : Request U) :
    boundary (I.process k s r).state ≤ boundary s + 1 := by
  cases r with
  | create u xs => cases s <;> cases xs <;> exact Nat.le_succ _
  | add | remove | update =>
    cases s with
    | none => exact Nat.le_succ _
    | some g =>
      rw [process]
      split
      · exact (g.issue_rank _ _).le
      · exact Nat.le_succ _
  | deliver u c x =>
    cases s with
    | none => exact Nat.le_succ _
    | some g => exact (g.deliver_rank u c x).trans_le (Nat.le_succ _)
  | _ => cases s <;> exact Nat.le_succ _

theorem plain_growth (I : Inputs U P) (k : Nat) (s : State U P) (r : Request U) :
    boundary (I.plain k s r).state.1 ≤ boundary s.1 + 1 := by
  cases r with
  | challenge | reveal => exact Nat.le_succ _
  | compromise u => exact I.process_growth k s.1 (.compromise u)
  | _ => exact I.process_growth k s.1 _

variable {I : Inputs U P} {s : State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
  {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem FollowsRoots.mono (many : I.FollowsRoots k roots s a) (le : ∀ p, roots p → other p) :
    I.FollowsRoots k other s a := by
  induction a generalizing s with
  | stop => trivial
  | ask _ _ ih => exact ⟨many.1.mono le, fun y ↦ ih y (many.2 y)⟩

theorem Multi.mono (many : I.Multi k A roots) (le : ∀ p, roots p → other p) :
    I.Multi k A other := FollowsRoots.mono many le

theorem FollowsRoots.bounded (many : I.FollowsRoots k roots s a) {remaining : Nat}
    (limit : a.Within remaining) (room : boundary s.1 + remaining ≤ q + 1) :
    I.FollowsRoots k (fun p ↦ roots p ∧ p.op ≤ q) s a := by
  induction a generalizing s remaining with
  | stop => trivial
  | ask r next ih =>
    cases remaining with
    | zero => contradiction
    | succ m =>
      have growth := I.plain_growth k s r
      exact ⟨many.1.bounded (by omega), fun y ↦ ih y (many.2 y) (limit y) (by omega)⟩

theorem Multi.bounded (many : I.Multi k A roots) (queries : Game.QueryBound A q) :
    I.Multi k A (fun p ↦ roots p ∧ p.op ≤ q) := by
  apply FollowsRoots.bounded many (queries _)
  change 1 + q ≤ q + 1
  omega

end Inputs
end Proofs.BeeKEM.Security.Live.Public
