module

public import Proofs.BeeKEM.Security.LiveOpen
public import Proofs.BeeKEM.Security.LiveWaveBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public.Layer

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

def Paired (a b c d : T) : Prop := (a = b ∧ c = d) ∨ (a = c ∧ b = d)

theorem Paired.map {a b c d : T} (h : Paired a b c d) (f : T → V) :
    Paired (f a) (f b) (f c) (f d) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact .inl ⟨congrArg _ h₁, congrArg _ h₂⟩
  · exact .inr ⟨congrArg _ h₁, congrArg _ h₂⟩

abbrev Branch (U : Type) (P : Suite) (n : Nat) :=
  Strategy U (Controller.Reply n (Reply U P))

variable (f g : Root U P → Bits n) (pol : ReadTree.Policy (Bits n))

def compareTrees (a b : Program U P n T) : Prop :=
  Paired ((a.fill f).eval pol) ((a.fill g).eval pol)
    ((b.fill f).eval pol) ((b.fill g).eval pol)

theorem reading_step (r : Request U) (j : Nat) (a : Frame U P)
    (l v : Controller.Reply n (Reply U P) → Program U P n T)
    (read : ∀ p, a.reply = .inr (some p) → f p = g p)
    (tail : ∀ y, compareTrees f g pol (l y) (v y)) :
    compareTrees f g pol (reading r j a l) (reading r j a v) := by
  unfold reading
  split
  · exact tail _
  · exact tail _
  · rename_i p hit
    have same := read p hit
    split
    · simp only [compareTrees, Program.fill, ReadTree.eval, same]
      exact tail _
    · simp only [compareTrees, Program.fill, ReadTree.eval, same]
      exact tail _

variable [DecidableEq U] (I : Inputs U P) (k : Nat)

theorem unrestricted (s : State U P) (a : Branch U P n) :
    I.FollowsOpen k (fun _ ↦ True) (fun _ _ ↦ True) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨?_, fun y ↦ ih y _⟩
    cases r with
    | compromise => exact fun _ _ ↦ trivial
    | update => cases s.1 <;> simp [Inputs.OpenAt, Admits]
    | _ => cases s.1 <;> trivial

def Aside (o : Nat) (p : Root U P) := p.op ≠ o

theorem first_update {s : State U P} {r : Request U} {o : Nat}
    (needed : ¬ I.OpenAt k (Aside o) (fun _ _ ↦ True) s.1 r) :
    ∃ u, r = .update u ∧ ∃ b, s.1 = some b ∧
      ((b.tree u).key u).isSome = true ∧ b.rank = o := by
  cases r with
  | compromise => exact (needed (fun _ _ ↦ trivial)).elim
  | update u =>
    refine ⟨u, rfl, ?_⟩
    cases eq : s.1 with
    | none =>
      rw [eq] at needed
      exact (needed trivial).elim
    | some b =>
      rw [eq] at needed
      exact ⟨b, rfl, Classical.byContradiction fun no ↦ needed (fun y ↦ (no y).elim),
        Classical.byContradiction fun no ↦ needed (fun _ ↦ no)⟩
  | _ => cases eq : s.1 <;> rw [eq] at needed <;> exact (needed trivial).elim

end Proofs.BeeKEM.Security.Live.Public.Layer
