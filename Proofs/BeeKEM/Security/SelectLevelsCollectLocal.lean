module

public import Proofs.BeeKEM.Security.SelectLevelsPaddingRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable (C : Actor U (Response U P n) σ) (c : Nat)

inductive History : Nat → List P.PK → σ → Prop
  | start (y : Response U P n) : History 0 [] (C.boot y).value
  | after {i l s r} (seen : History i l s) (go : (C.move s).value = .inr r)
      (y : Response U P n) :
      History (i+1) (advance c l r y) (C.resume s y).value

def Local (q : Nat) : Prop :=
  ∀ d l s, History C c d l s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (z : Snapshot U P) (fill : P.SK),
      (C.resume s (.inl (.snapshot {z with held := z.held.map (FirstKey.expose fill l.toFinset)}))).value =
        (C.resume s (.inl (.snapshot z))).value

def Respects (A : Veil.Player U P n) : Prop := ∀ fill : P.SK, player fill c A = A

variable {C c} {s : σ} {l : List P.PK} {r : Request U}

theorem History.reached (reach : History C c d l s) : C.Reached d s := by
  induction reach with
  | start y => exact .start y
  | after _ go y ih => exact .after ih go y

theorem of_public (ok : Redact.PublicOnly C q) : Local C c q :=
  fun d l s reach lt x go z fill ↦
    ok d s reach.reached lt x go z _ (FirstKey.same_keys fill l.toFinset z.held)

theorem Local.response (ok : Local C c q) (reach : History C c d l s)
    (lt : d < q) (go : (C.move s).value = .inr r) (fill : P.SK) (y : Response U P n) :
    (C.resume s (masked fill l r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot z => exact ok d l s reach lt x go z fill
      | _ => rfl
    · rfl
  | _ => rfl

theorem Local.compile (ok : Local C c q) (reach : History C c d l s)
    (room : d+j ≤ q) (fill : P.SK) :
    adapt fill c l (C.compile j s) = C.compile j s := by
  induction j generalizing d l s with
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

theorem Local.respects (ok : Local C c q) : Respects c (C.player q) :=
  fun fill ↦ funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le fill

theorem limited (fill : P.SK) (c : Nat) {a : Strategy U (Response U P n)} (lim : a.Within q)
    (l : List P.PK) : (adapt fill c l a).Within q := by
  induction a generalizing l q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun _ ↦ ih _ (lim _) _

theorem budget (fill : P.SK) (c : Nat) {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    Game.QueryBound (player fill c A) q :=
  fun y ↦ limited fill c (lim y) []

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
