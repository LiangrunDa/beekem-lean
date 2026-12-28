module

public import Proofs.BeeKEM.Security.LiveWaveSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U Ω : Type} {P : Suite} {n k h q : Nat} [DecidableEq U]

namespace Wave

def Verified (I : Public.Inputs U P) (s : Option (Public.Group U P)) : Prop :=
  ∀ g, s = some g → Authentic I g

variable {I : Public.Inputs U P} {s : Option (Public.Group U P)} {g : Public.Group U P}

theorem Verified.some (h : Authentic I g) : Verified I (some g) :=
  fun _ eq ↦ Option.some.inj eq ▸ h

theorem Verified.process (h : Verified I s) (k : Nat) (r : Request U) :
    Verified I (I.process k s r).state := by
  cases r with
  | create u xs =>
    cases s with
    | some => cases xs <;> exact h
    | none =>
      cases xs with
      | nil => exact Verified.some (Authentic.create _ _)
      | cons => exact h
  | add u a =>
    cases s with
    | none => exact h
    | some g =>
      rw [Public.Inputs.process]
      split
      · exact Verified.some ((h _ rfl).publish u (.add a (I.initial a)) rfl)
      · exact h
  | remove u a =>
    cases s with
    | none => exact h
    | some g =>
      rw [Public.Inputs.process]
      split
      · exact Verified.some ((h _ rfl).publish u (.remove a ((g.tree u).direct a)) trivial)
      · exact h
  | update u =>
    cases s with
    | none => exact h
    | some g =>
      rw [Public.Inputs.process]
      split
      · exact Verified.some ((h _ rfl).publish u
          (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) rfl)
      · exact h
  | deliver u c a =>
    cases s with
    | none => exact h
    | some g => exact (h _ rfl).deliver u c a
  | _ => cases s <;> exact h

theorem Verified.step {s : Public.State U P} (h : Verified I s.1) (k : Nat) (r : Request U) :
    Verified I (I.plain k s r).state.1 := by
  cases r with
  | challenge | reveal => exact h
  | _ => exact h.process k _

variable {D : Data U Ω P n} {x : Ω} {roots : Public.Root U P → Prop}

theorem Verified.admits {r : Request U} (h : Verified (D.publicInputs x) s)
    (ok : Public.Admits roots s r) :
    Public.Admits (fun p ↦ (p.tree.Perfect ∧ roots p ∧ ProvedPeerSources D x p) ∧
      0 < p.op) s r := by
  cases r with
  | update u =>
    cases s with
    | none => trivial
    | some g =>
      intro accepted
      have pf : (g.tree u).Perfect := (materialize_fits _ _).perfect
      exact ⟨⟨pf, ok accepted, (h _ rfl).sources u⟩, Nat.succ_pos _⟩
  | _ => cases s <;> exact ok

theorem Verified.follows {s : Public.State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
    (h : Verified (D.publicInputs x) s.1) (ok : (D.publicInputs x).FollowsRoots k roots s a) :
    (D.publicInputs x).FollowsRoots k
      (fun p ↦ (p.tree.Perfect ∧ roots p ∧ ProvedPeerSources D x p) ∧ 0 < p.op) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r _ ih =>
    exact ⟨h.admits ok.1, fun y ↦ ih y (h.step k r) (ok.2 y)⟩

end Wave

namespace Data

variable (D : Data U Ω P n) (x : Ω) {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem wave_sources {roots : Public.Root U P → Prop}
    (ok : (D.publicInputs x).Multi k A roots) :
    (D.publicInputs x).Multi k A
      (fun p ↦ (p.tree.Perfect ∧ roots p ∧ ProvedPeerSources D x p) ∧ 0 < p.op) :=
  Wave.Verified.follows (s := (none, ∅)) (fun _ eq ↦ nomatch eq) ok

theorem wave_multi (height : (D.publicInputs x).Multi k A (fun p ↦ p.tree.depth = h)) :
    (D.publicInputs x).Multi k A
      (fun p ↦ p.tree.Perfect ∧ p.tree.depth = h ∧ ProvedPeerSources D x p) :=
  (D.wave_sources x height).mono (fun _ valid ↦ valid.1)

theorem wave_bounded (height : (D.publicInputs x).Multi k A (fun p ↦ p.tree.depth = h))
    (queries : Game.QueryBound A q) :
    (D.publicInputs x).Multi k A (fun p ↦
      (p.tree.Perfect ∧ p.tree.depth = h ∧ ProvedPeerSources D x p) ∧ 0 < p.op ∧ p.op ≤ q) :=
  ((D.wave_sources x height).bounded queries).mono
    (fun _ valid ↦ ⟨valid.1.1, valid.1.2, valid.2⟩)

end Data
end Proofs.BeeKEM.Security.Live
