module

public import Proofs.BeeKEM.Security.CommonPrefixAlong

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Decision

variable (J : X → Design m q k L M)
    (mark : User m → Bool) (hh : 0 < h) (fill : P.SK) (g : MapKey P n)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool)
    (F : Opening P n m X)

theorem check_iff (matchKey : Matches g e f) (v : Wide.Valid K x) (r₀ : Fin L)
    (u : Transcript (User m)) :
    let T := decideTree (q := q) mark hh fill g k F
    let i := selected F (generate m q h hh K e) f x t w k
    Decision.check (extend J) (T.eval (tape x)) = true ∧
        (extend J (T.value (tape x))).ok u = true ↔
      (∀ r, Works mark hh fill k K e f x t w F ((J i).mask r)) ∧ (J i).ok u = true := by
  intro T i
  rw [permitted_check]
  have eq (r : Fin L) (a : X) :
      T.value (tape x) = some a ∧ permitted ((J a).mask r) T (tape x) ↔
        i = a ∧ Works mark hh fill k K e f x t w F ((J a).mask r) :=
    decide_iff mark hh fill g k K e f x t w F matchKey v _ _
  constructor
  · rintro ⟨ok,hit⟩
    cases hv : T.value (tape x) with
    | none =>
      rw [hv] at hit
      exact (Bool.false_ne_true hit).elim
    | some a =>
      rw [hv] at ok hit
      have same := ((eq r₀ a).mp ⟨hv,ok r₀⟩).1
      rw [same]
      exact ⟨fun r ↦ ((eq r a).mp ⟨hv,ok r⟩).2,hit⟩
  · rintro ⟨path,hit⟩
    have good (r) := (eq r i).mpr ⟨rfl,path r⟩
    rw [(good r₀).1]
    exact ⟨fun r ↦ (good r).2, hit⟩

theorem choose_iff (matchKey : Matches g e f) (v : Wide.Valid K x) (r₀ : Fin L)
    (a : X) :
    let T := decideTree (q := q) mark hh fill g k F
    Decision.certified (extend J) T (tape x) = some (some a) ↔
      selected F (generate m q h hh K e) f x t w k = a ∧
        ∀ r, Works mark hh fill k K e f x t w F ((J a).mask r) := by
  intro T
  rw [certified_iff, permitted_check]
  change (∀ r, permitted ((extend J (T.value (tape x))).mask r) T (tape x)) ∧
    T.value (tape x) = some a ↔ _
  have eq (r : Fin L) := decide_iff mark hh fill g k K e f x t w F matchKey v
    ((J a).mask r) a
  constructor
  · rintro ⟨ok,hit⟩
    rw [hit] at ok
    exact ⟨((eq r₀).mp ⟨hit,ok r₀⟩).1, fun r ↦ ((eq r).mp ⟨hit,ok r⟩).2⟩
  · rintro ⟨sel,path⟩
    have good (r) := (eq r).mpr ⟨sel,path r⟩
    have hv : T.value (tape x) = some a := (good r₀).1
    rw [hv]
    exact ⟨fun r ↦ (good r).2,rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
