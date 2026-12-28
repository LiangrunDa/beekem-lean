module

public import Proofs.BeeKEM.Security.RawPinned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public.Layer

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

variable [DecidableEq U] {I J : Inputs U P} {f g : Root U P → Bits n} {o : Nat}

structure Separated (I J : Inputs U P) (f g : Root U P → Bits n) (o : Nat) : Prop where
  initial : I.initial = J.initial
  held : I.compromise = J.compromise
  off : ∀ p, Aside o p → f p = g p
  stable : ∀ p : Root U P, Aside o p →
    I.patch p.author p.op p.tree = J.patch p.author p.op p.tree
  atRoot : ∀ p : Root U P, p.op = o → f p = g p ∨
    I.patch p.author p.op p.tree = J.patch p.author p.op p.tree

theorem Separated.script (h : Separated I J f g o) (pol : ReadTree.Policy (Bits n))
    (k : Nat) (s : State U P) (absent : Covered s.1 (Aside o)) (j : Nat)
    (save : Transcript U → T) (a : Branch U P n) :
    compareTrees f g pol (I.script k s j save a) (J.script k s j save a) := by
  induction a generalizing s j save with
  | stop => exact .inr ⟨rfl,rfl⟩
  | ask r next ih =>
    by_cases away : I.OpenAt k (Aside o) (fun _ _ ↦ True) s.1 r
    · have eq := I.plain_eq J (s := s) (k := k)
        (away.needs h.initial h.stable (fun _ _ _ ↦ by rw [h.held]))
      rw [Inputs.script, Inputs.script]
      dsimp only
      rw [← eq]
      apply reading_step
      · exact fun p hit ↦ h.off p (I.read_covered k absent hit)
      · exact fun y ↦ ih y _ (away.covered absent) _ _
    · obtain ⟨u, rfl, b, state, ok, rank⟩ := first_update I k (s := s) away
      rcases h.atRoot ⟨u,b.rank,b.tree u⟩ rank with same | same
      · exact .inl ⟨congrArg (ReadTree.eval pol)
          (after_same_value k j save next I state ok h.off rank same),
          congrArg (ReadTree.eval pol)
          (after_same_value k j save next J state ok h.off rank same)⟩
      · rw [after_same_patch k j save next state ok rank h.initial h.held h.stable same]
        exact .inr ⟨rfl,rfl⟩

theorem Separated.tree (h : Separated I J f g o) (pol : ReadTree.Policy (Bits n))
    (k : Nat) (A : Game.Player U (Controller.Reply n (Reply U P))) :
    compareTrees f g pol (I.tree A k) (J.tree A k) := by
  rw [Inputs.tree, Inputs.tree, ← h.initial]
  exact h.script pol k (none, ∅) (covered_none _) 0 id _

end Proofs.BeeKEM.Security.Live.Public.Layer
