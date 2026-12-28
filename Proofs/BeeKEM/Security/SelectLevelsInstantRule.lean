module

public import Proofs.BeeKEM.Security.SelectLevelsFilterBudgets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Reserve (Policy skip)

abbrev Rule (U : Type) := U → Nat → Bool

instance : Policy U (Rule U) where
  skip p x e := p x e = true
  dec _ _ _ := inferInstance

variable {α : Type} [Policy U α]

def flags (d : α) : Rule U := fun x e ↦ decide (skip d x e)

theorem probe_flags (d : α) (r : Request U) (y : Response U P n) :
    Reserve.probe (flags d) r y = Reserve.probe d r y := by
  cases r with
  | update x =>
    rcases y with z|_
    · cases z with
      | published j e =>
        change (if flags d x e.id = true then _ else _) = _
        simp only [flags,decide_eq_true_eq,Reserve.probe]
      | _ => rfl
    · rfl
  | _ => rfl

def pending (p : Rule U) (r : Request U) (y : Response U P n) : Option U :=
  (Reserve.probe p r y).map Prod.fst

theorem triggered {p : Rule U} {r : Request U} {y : Response U P n} {x : U}
    (yes : pending p r y = some x) :
    r = .update x ∧ ∃ j e, y = .inl (.published j e) ∧ 0 < e.id ∧ p x e.id = false ∧
      ∃ u pk, e.msg.fresh = some (u,pk) := by
  obtain ⟨⟨z,k⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨rfl,j,e,rfl,pos,u,eq⟩ := Collect.trigger (Reserve.plain p hit)
  refine ⟨rfl,j,e,rfl,pos,?_,u,k,eq⟩
  change (if p z e.id = true then none else _) = some _ at hit
  exact Bool.eq_false_iff.mpr fun h ↦ by rw [ite_eq_left h] at hit; contradiction

def Exact (p : Rule U) : Option U → Strategy U (Response U P n) → Prop
  | a, .stop _ => a = none
  | a, .ask r next =>
    (∀ x, r = .compromise x ↔ a = some x) ∧
    ∀ y, Exact p (pending p r y) (next y)

def Strict (p : Rule (User m)) (A : Veil.Player (User m) P n) :=
  ∃ B : Collect.Bag P → Veil.Player (User m) P n,
    A = Reserve.preload (Reserve.ids m) B ∧ ∀ l y, Exact p none (B l y)

def Ready (p : Rule U) : Option U → Strategy U (Response U P n) → Prop
  | a, .stop _ => a = none
  | a, .ask r next =>
    (∀ x, a = some x → r = .compromise x) ∧
    (a = none → ∀ x, r = .compromise x → ∀ (s : Snapshot U P) l,
      l.map Prod.fst = s.held.map Prod.fst →
      next (.inl (.snapshot {s with held := l})) = next (.inl (.snapshot s))) ∧
    ∀ y, Ready p (pending p r y) (next y)

def Available (p : Rule U) (A : Veil.Player U P n) := ∀ y, Ready p none (A y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
