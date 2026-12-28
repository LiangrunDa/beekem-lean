module

public import Proofs.BeeKEM.Security.LiveAdaptivePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} {g d z : Public.Group U P}

structure Advance (g d : Public.Group U P) : Prop where
  old : Recovery.Trail g d
  rank : g.rank ≤ d.rank
  inbox : ∀ x, g.inbox x ⊆ d.inbox x

namespace Advance

theorem refl (g : Public.Group U P) : Advance g g :=
  ⟨Recovery.Trail.refl _, le_rfl, fun _ ↦ Finset.Subset.refl _⟩

theorem trans (one : Advance g d) (two : Advance d z) : Advance g z :=
  ⟨one.old.trans two.old, one.rank.trans two.rank, fun x ↦ (one.inbox x).trans (two.inbox x)⟩

variable [DecidableEq U]

theorem publish (g : Public.Group U P) (u : U) (m : Message U P) :
    Advance g (g.publish u m) := by
  refine ⟨Recovery.Trail.publish _ _, ?_, fun x ↦ ?_⟩
  · have eq : (g.publish u m).rank = g.rank + 1 := nextId_insert _
    exact eq.symm ▸ Nat.le_succ _
  · change g.inbox x ⊆ g.advance u x
    rw [Public.Group.advance]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

theorem receive (g : Public.Group U P) (x : U) (i : Nat) (seen : i ∈ g.seen) :
    Advance g (g.receive x i seen) := by
  refine ⟨⟨Finset.Subset.refl _, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, le_rfl, fun u ↦ ?_⟩
  change g.inbox u ⊆ g.merge x i u
  rw [Public.Group.merge]
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem deliver (g : Public.Group U P) (u : U) (c : Nat) (x : U) :
    ∃ d, (g.deliver u c x).state = some d ∧ Advance g d := by
  unfold Public.Group.deliver
  split
  · exact ⟨g, rfl, refl _⟩
  · split_ifs
    · exact ⟨_, rfl, receive _ _ _ _⟩
    · exact ⟨g, rfl, refl _⟩
    · exact ⟨g, rfl, refl _⟩

end Advance

def Local (v : Status U) (g d : Public.Group U P) : Query U → Prop
  | .challenge .. => False
  | .update _ i | .add _ _ i => i = 0 ∨ i = g.rank ∧ i < d.rank
  | .compromise x s => v.eligible x ∧ s = g.inbox x
  | _ => True

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool) (j : Nat)
    (v : Status U) (g : Public.Group U P) (used : Finset (U × Nat))

theorem step {r : Request U} (ok : v.permits r) :
    let a := I.plain k (some g, used) r
    let q := r.record a
    ∃ d, a.state.1 = some d ∧ Advance g d ∧ Local v g d q ∧
      v.observe r (Public.responseAt out t w j r a) = v.record q := by
  have nonzero : g.rank ≠ 0 := Nat.succ_ne_zero _
  have newer (u : U) (m : Message U P) : g.rank < (g.publish u m).rank := by
    rw [show (g.publish u m).rank = g.rank + 1 from nextId_insert _]
    exact Nat.lt_succ_self _
  cases r with
  | create u others => cases others <;> exact ⟨g, rfl, .refl _, trivial, rfl⟩
  | remove =>
    simp only [Public.Inputs.plain, Public.Inputs.process]
    split
    · exact ⟨_, rfl, .publish _ _ _, trivial, rfl⟩
    · exact ⟨_, rfl, .refl _, trivial, rfl⟩
  | update | add =>
    simp only [Public.Inputs.plain, Public.Inputs.process]
    split
    · refine ⟨_, rfl, .publish _ _ _, .inr ⟨rfl, newer _ _⟩, ?_⟩
      simp only [Request.record, Public.Group.issue, Status.record, ite_eq_right nonzero]
      rfl
    · exact ⟨_, rfl, .refl _, .inl rfl, rfl⟩
  | deliver u c x =>
    obtain ⟨d, eq, old⟩ := Advance.deliver g u c x
    exact ⟨d, eq, old, trivial, rfl⟩
  | challenge => exact False.elim ok
  | compromise => exact ⟨g, rfl, .refl _, ⟨ok, rfl⟩, rfl⟩
  | reveal => exact ⟨g, rfl, .refl _, trivial, rfl⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
