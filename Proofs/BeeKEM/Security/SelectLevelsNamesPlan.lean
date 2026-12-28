module

public import Proofs.BeeKEM.Security.SelectLevelsNamesNetwork

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

variable [DecidableEq U] [DecidableEq V]

theorem direct (t : Tree U P) (u : U) : (tree f t).direct (f u) = t.direct u := by
  induction t with
  | node _ _ _ il ir => simp only [tree,Tree.direct,key,il,ir]
  | leaf => simp only [tree,Tree.direct,f.injective.eq_iff]
  | _ => rfl

theorem plan (t : Tree U P) (K : Keys P) (u : U) (τ : Tape P) :
    (tree f t).plan K (f u) τ = t.plan K u τ := by
  induction t with
  | node _ _ _ il ir => simp only [tree,Tree.plan,key,depth,resolve,il,ir]
  | _ => rfl

omit [DecidableEq V] in
theorem plan_eq {t : Tree U P} (ok : t.Perfect) (K : Keys P) (u : U)
    {τ σ : Tape P} (actual : ∀ l ≤ t.depth, τ.key l = σ.key l)
    (extra : ∀ j < t.depth, τ.dummy (j+1) = σ.dummy (j+1))
    (coins : τ.coins = σ.coins) : t.plan K u τ = t.plan K u σ := by
  induction t with
  | node a b vs ia ib =>
    obtain ⟨left,right,eq⟩ := ok
    simp only [Tree.depth] at actual extra
    have x := ia left (fun l le ↦ actual l (by omega)) (fun j lt ↦ extra j (by omega))
    have y := ib right (fun l le ↦ actual l (by omega)) (fun j lt ↦ extra j (by omega))
    simp only [Tree.plan,x,y,Plan.extend,actual _ le_rfl,extra _ (Nat.lt_succ_self _),coins]
  | _ => simp only [Tree.plan,actual 0 (Nat.zero_le _)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
