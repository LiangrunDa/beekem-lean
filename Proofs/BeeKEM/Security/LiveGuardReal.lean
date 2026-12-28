module

public import Proofs.BeeKEM.Security.LiveGuardExact
public import Proofs.BeeKEM.Security.LiveGuardSnapshot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat}

namespace Public.Inputs

variable [DecidableEq U] (I : Inputs U P) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    {out other : Root U P → Bits n}

theorem releases_eq (off : ∀ p, p.op - 1 ≠ i → out p = other p)
    (passed : Bool) (s : State U P) (a : Strategy U (Controller.Reply n (Reply U P))) :
    I.releases k i t dummy z out passed s a = I.releases k i t dummy z other passed s a := by
  induction a generalizing s passed with
  | stop => rfl
  | ask r _ ih =>
    have needs : NeedsRoot i out other r (I.plain k s r) := fun p _ h _ ↦ off p h
    rw [releases, releases]
    dsimp only
    rw [move_eq i t dummy z out passed needs]
    cases move i t dummy z other passed r (I.plain k s r) with
    | none => rfl
    | some b => exact congrArg (List.append _) (ih b.2 b.1 _)

theorem wallets_mask (out : Root U P → Bits n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) :
    I.wallets k i t dummy z (offTarget i dummy (fun p _ ↦ out p)) A =
      I.wallets k i t dummy z out A := by
  unfold wallets
  apply I.releases_eq
  intro p ne
  rw [offTarget, dite_eq_right ne]

end Public.Inputs

namespace Data

section General

variable [DecidableEq U] (D : Data U Ω P n) (x : Ω) (k : Nat)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (i : Nat) (t : Nat → Bits n)
    (dummy z : Bits n) (pick : Public.Root U P → Bool) (give : U → P.PK → Bool)

theorem guarded_iff (tr : Transcript U) :
    (D.publicInputs x).guarded k i t dummy z (fun p _ ↦ D.rootOutput x p) pick give A = some tr ↔
      (D.publicInputs x).select k i t dummy z (fun p _ ↦ D.rootOutput x p) A = some tr ∧
      (∃ p, D.targetRoot x k A i t = some p ∧ pick p = true) ∧
      Public.Given (P := P) give ((D.publicInputs x).wallets k i t dummy z (D.rootOutput x) A) := by
  rw [Public.Inputs.guarded_iff, Public.Inputs.wallets_mask]
  rfl

theorem guard_accept :
    (∃ tr, (D.publicInputs x).guarded k i t dummy z (fun p _ ↦ D.rootOutput x p) pick give A =
        some tr ∧ Game.Accept k true tr) ↔
      Public.accept k z ((D.controller.tree A k x).continuation i t) ∧
      (∃ p, D.targetRoot x k A i t = some p ∧ pick p = true) ∧
      Public.Given (P := P) give ((D.publicInputs x).wallets k i t dummy z (D.rootOutput x) A) := by
  rw [← D.select_accept x k A i t dummy z]
  simp only [D.guarded_iff]
  exact ⟨fun ⟨tr, ⟨sel, h⟩, yes⟩ ↦ ⟨⟨tr, sel, yes⟩, h⟩,
    fun ⟨⟨tr, sel, yes⟩, h⟩ ↦ ⟨tr, ⟨sel, h⟩, yes⟩⟩

end General

open Series

variable {D : Data Bool Ω P n} {i k : Nat} {ω : Coins Ω (Bits n)} {w : Nat → Bool}
    {t : Nat → Bits n} {dummy z : Bits n} {A : Game.Player Bool (Pair.Response P n)}
    {out : Public.Root Bool P → Bits n}

theorem LinesUp.given_iff (same : D.LinesUp k i t dummy z out ω w A)
    (give : Bool → P.PK → Bool) :
    Public.Given (P := P) give ((D.publicInputs ω.1).wallets k i t dummy z out A) ↔
      ∀ x s, (x, s) ∈ snapshots D k ω w A → ∀ p ∈ s.held.map Prod.fst, give x p = true := by
  refine ⟨?_, same.given⟩
  rw [same.wallets]
  intro good x s mem
  exact good x _ (List.mem_map_of_mem mem)

theorem LinesUp.guarded_iff (same : D.LinesUp k i t dummy z (D.rootOutput ω.1) ω w A)
    (pick : Public.Root Bool P → Bool) (give : Bool → P.PK → Bool) (tr : Transcript Bool) :
    (D.publicInputs ω.1).guarded k i t dummy z (fun p _ ↦ D.rootOutput ω.1 p) pick give A =
      some tr ↔
      (D.publicInputs ω.1).select k i t dummy z (fun p _ ↦ D.rootOutput ω.1 p) A = some tr ∧
      (∃ p, D.targetRoot ω.1 k A i t = some p ∧ pick p = true) ∧
      ∀ x s, (x, s) ∈ snapshots D k ω w A → ∀ p ∈ s.held.map Prod.fst, give x p = true := by
  rw [D.guarded_iff, same.given_iff]

theorem LinesUp.guard_accept (same : D.LinesUp k i t dummy z (D.rootOutput ω.1) ω w A)
    (pick : Public.Root Bool P → Bool) (give : Bool → P.PK → Bool) :
    (∃ tr, (D.publicInputs ω.1).guarded k i t dummy z (fun p _ ↦ D.rootOutput ω.1 p)
        pick give A = some tr ∧ Game.Accept k true tr) ↔
      Public.accept k z ((D.controller.tree A k ω.1).continuation i t) ∧
      (∃ p, D.targetRoot ω.1 k A i t = some p ∧ pick p = true) ∧
      ∀ x s, (x, s) ∈ snapshots D k ω w A → ∀ p ∈ s.held.map Prod.fst, give x p = true := by
  rw [D.guard_accept, same.given_iff]

end Data
end Proofs.BeeKEM.Security.Live
