module

public import Proofs.BeeKEM.Security.SelectLevelsRedactActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat)

theorem limited {a : Strategy U (Response U P n)} (lim : a.Within q)
    (hello : Response U P n) (g : Veil.Cache U P) : (extend fill k hello g a).Within q := by
  induction a generalizing q g with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [extend]
      exact fun _ ↦ ih _ (lim _) _

theorem bound {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    Game.QueryBound (overlay fill k A) q := fun y ↦ limited fill k (lim y) _ _

theorem fixed {i : Target.Choice m q} {v : Target.ViewState (User m)}
    {a : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v a)
    (hello : Response (User m) P n) (g : Veil.Cache (User m) P) :
    Target.Fixed i j v (extend fill k hello g a) := by
  induction a generalizing j v g with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [extend,Target.Fixed]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem before {i : Target.Choice m q} {A : Veil.Player (User m) P n} (ok : Target.Before i A) :
    Target.Before i (overlay fill k A) := fun y ↦ fixed fill k (ok y) _ _

theorem event (p : Veil.Plan U) (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player U P n) (b : Bool) :
    D.derivedEvent f (fun x ↦ Veil.limit p (overlay fill k (B x))) k b =
      D.derivedEvent f (fun x ↦ player fill p (B x)) k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (actual fill k p D f ω (fun _ ↦ b) (B ω.1)).1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (p : Veil.Plan (User m))

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ Veil.limit p (overlay fill k (A ids))) k =
      Derived.rate hh K e enc decode S (fun ids ↦ player fill p (A ids)) k := by
  funext c
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event fill k p (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) c)

theorem raw_rate (q : Nat) (A : Veil.Player (User m) P n) :
    Plain.rate (q := q) hh K e S (Veil.limit p (overlay fill k A)) k =
      Plain.rate (q := q) hh K e S (player fill p A) k := by
  funext c
  have eq := event fill k p (generate m q h hh K e) Data.unchanged (fun _ ↦ A) c
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
