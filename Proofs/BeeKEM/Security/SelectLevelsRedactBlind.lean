module

public import Proofs.BeeKEM.Security.SelectLevelsRedactCurve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

def Independent (A : Veil.Player U P n) :=
  ∀ (fill : P.SK) (p : Veil.Plan U), player fill p A = A

variable (C : Actor U (Response U P n) σ)

def PublicOnly (q : Nat) : Prop :=
  ∀ d s, C.Reached d s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (v : Snapshot U P) (l : List (P.PK × P.SK)), l.map Prod.fst = v.held.map Prod.fst →
      (C.resume s (.inl (.snapshot {v with held := l}))).value =
        (C.resume s (.inl (.snapshot v))).value

variable {C} {s : σ} {r : Request U}

theorem PublicOnly.response (ok : PublicOnly C q) (reach : C.Reached d s)
    (lt : d < q) (go : (C.move s).value = .inr r) (fill : P.SK)
    (p : Veil.Plan U) (y : Response U P n) :
    (C.resume s (deliver fill p d r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot v => exact ok d s reach lt x go v _ (keys _ _ _)
      | _ => rfl
    · rfl
  | _ => rfl

theorem PublicOnly.compile (ok : PublicOnly C q) (reach : C.Reached d s)
    (room : d+j ≤ q) (fill : P.SK) (p : Veil.Plan U) :
    adapt fill p d (C.compile j s) = C.compile j s := by
  induction j generalizing d s with
  | zero => rfl
  | succ j ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      dsimp only [adapt]
      congr 1
      funext y
      rw [ok.response reach (by omega) go]
      exact ih (.after reach go y) (by omega)

theorem PublicOnly.independent (ok : PublicOnly C q) : Independent (C.player q) :=
  fun fill p ↦ funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le fill p

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
