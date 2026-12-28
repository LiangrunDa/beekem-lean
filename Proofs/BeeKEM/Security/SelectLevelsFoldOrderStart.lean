module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeBounded
public import Proofs.BeeKEM.Security.SelectLevelsInstantAll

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

def Prefix (p : Rule U) : List U → Strategy U (Response U P n) → Prop
  | [], t => Exact p none t
  | _ :: _, .stop _ => False
  | x :: ys, .ask r next => r = .compromise x ∧ ∀ y, Prefix p ys (next y)

def Ordered (p : Rule (User m)) (A : Veil.Player (User m) P n) :=
  ∀ y, Prefix p (Reserve.ids m) (A y)

theorem start_prefix (f : Collect.Bag P → Strategy U (Response U P n))
    (ok : ∀ l, Exact p none (f l)) (xs : List U) (l : Collect.Bag P) :
    Prefix p xs (Reserve.start f xs l) := by
  induction xs generalizing l with
  | nil => exact ok l
  | cons x xs ih => exact ⟨rfl,fun _ ↦ ih _⟩

theorem Strict.ordered {p : Rule (User m)} {A : Veil.Player (User m) P n}
    (ok : Strict p A) : Ordered p A := by
  obtain ⟨B,rfl,rule⟩ := ok
  exact fun y ↦ start_prefix (fun l ↦ B l y) (fun l ↦ rule l y) _ _

variable [DecidableEq U] (coins : Fin lo → Bits n)
    (g : Phase.Seen U P) (qs : List (Query U))

theorem Exact.wrap (ok : Exact p a s) :
    Exact p a (Phase.wrap k hi coins g qs j s) := by
  induction s generalizing g qs j a with
  | stop => exact ok
  | ask r next ih =>
    rw [Phase.wrap,Exact]
    rw [Exact] at ok
    constructor
    · intro x
      rw [← ok.1]
      cases r <;> simp [Phase.send]
      split <;> simp
    intro y
    have eq : pending p (Phase.send lo hi j r) y =
        pending p r (Phase.respond coins j r y) := by
      cases r <;> try rfl
      simp only [Phase.send]
      split <;> rfl
    rw [eq]
    exact ih _ _ _ (ok.2 _)

theorem Prefix.wrap (ok : Prefix p xs s) :
    Prefix p xs (Phase.wrap k hi coins g qs j s) := by
  induction xs generalizing g qs j s with
  | nil =>
    rw [Prefix] at ok ⊢
    exact Exact.wrap coins g qs ok
  | cons x xs ih =>
    cases s with
    | stop => contradiction
    | ask r next =>
      rw [Prefix] at ok
      obtain ⟨rfl,step⟩ := ok
      rw [Phase.wrap,Prefix]
      exact ⟨rfl,fun y ↦ ih _ _ (step y)⟩

theorem Ordered.stage {p : Rule (User m)} {A : Veil.Player (User m) P n} {Q N : Nat}
    (ok : Ordered p A) (J : Phase.Partition Q N) (k : Nat) (d : Phase.Seed n N Q) :
    Ordered p (Phase.stage J k d A) := by
  intro y
  unfold Phase.stage Phase.segment Phase.player
  exact Prefix.wrap _ _ _ (ok y)

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
