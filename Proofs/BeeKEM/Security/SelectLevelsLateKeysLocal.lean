module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u : Nat}

variable (C : Actor U (Response U P n) σ)

inductive History : Nat → Observe.State U → σ → Prop
  | start (y : Response U P n) : History 0 Observe.start (C.boot y).value
  | after {i t s r} (seen : History i t s) (go : (C.move s).value = .inr r)
      (y : Response U P n) :
      History (i+1) (Observe.step t r).value (C.resume s y).value

def Local (q c : Nat) : Prop :=
  ∀ d v s, History C d v s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (z : Snapshot U P), rotations v.log z.seen x c < z.held.length →
    ∀ (l : List (P.PK × P.SK)), l.map Prod.fst = z.held.map Prod.fst →
      (C.resume s (.inl (.snapshot {z with held := l}))).value =
        (C.resume s (.inl (.snapshot z))).value

def Respects (c : Nat) (A : Player U P n) : Prop := ∀ fill : P.SK, sanitize fill c A = A

variable {C} {c : Nat} {s : σ} {v : Observe.State U} {r : Request U}

theorem History.reached (reach : History C d v s) : C.Reached d s := by
  induction reach with
  | start y => exact .start y
  | after _ go y ih => exact .after ih go y

theorem of_public (ok : Redact.PublicOnly C q) : Local C q c :=
  fun d _ s reach lt x go z _ ↦ ok d s reach.reached lt x go z

theorem Local.response (ok : Local C q c) (reach : History C d v s)
    (lt : d < q) (go : (C.move s).value = .inr r) (fill : P.SK) (y : Response U P n) :
    (C.resume s (bySize fill c v r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot z =>
        rw [bySize]
        split
        · rfl
        · rename_i bad
          exact ok d v s reach lt x go z (lt_of_not_ge bad) _ (Redact.keys _ _ _)
      | _ => rfl
    · rfl
  | _ => rfl

theorem Local.compile (ok : Local C q c) (reach : History C d v s)
    (room : d+j ≤ q) (fill : P.SK) :
    rewriteReplies fill c v (C.compile j s) = C.compile j s := by
  induction j generalizing d v s with
  | zero => rfl
  | succ j ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      dsimp only [rewriteReplies]
      congr 1
      funext y
      rw [ok.response reach (by omega) go]
      exact ih (.after reach go y) (by omega)

theorem Local.respects (ok : Local C q c) : Respects c (C.player q) :=
  fun fill ↦ funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le fill

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
