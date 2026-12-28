module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

variable {U Ω : Type} {p : Rule U} {a : Option U} {s : Strategy U (Response U P n)}
    {xs : List U} {lo hi j k : Nat}

variable {X I : Type} [DecidableEq I] (F : Route.Plan U (Response U P n) X I)
    (i : I) (x : X)

theorem Exact.guard (ok : Exact p a s) :
    Exact p a ((F.policy i).guard false x s) := by
  induction s generalizing a x with
  | stop => exact ok
  | ask r next ih =>
    rw [Exact] at ok
    rw [Live.Monitor.Policy.guard]
    split
    · rw [Exact]
      exact ⟨ok.1,fun y ↦ ih y _ (ok.2 y)⟩
    rename_i no
    rw [Exact]
    cases a with
    | none => rfl
    | some u =>
      have eq := (ok.1 u).mpr rfl
      subst r
      exact (no ((F.admit_eq i _ _).mpr (.inl rfl))).elim

theorem Prefix.guard (ok : Prefix p xs s) :
    Prefix p xs ((F.policy i).guard false x s) := by
  induction xs generalizing x s with
  | nil =>
    rw [Prefix] at ok ⊢
    exact Exact.guard F i x ok
  | cons b xs ih =>
    cases s with
    | stop => contradiction
    | ask r next =>
      rw [Prefix] at ok
      obtain ⟨rfl,step⟩ := ok
      rw [Live.Monitor.Policy.guard,ite_eq_left ((F.admit_eq i x _).mpr (.inl rfl)),Prefix]
      exact ⟨rfl,fun y ↦ ih _ (step y)⟩

theorem Ordered.trim {p : Rule (User m)} {A : Veil.Player (User m) P n}
    (ok : Ordered p A) (G : Route.Plan (User m) (Response (User m) P n) X I) (b : I) :
    Ordered p (G.trim b A) :=
  fun y ↦ Prefix.guard G b _ (ok y)

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
