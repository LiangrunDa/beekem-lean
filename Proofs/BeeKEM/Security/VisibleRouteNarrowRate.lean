module

public import Proofs.BeeKEM.Security.VisibleRouteCouple

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open MeasureTheory IdealSecret SingleChallenge Batch.Path Agreement
open scoped ENNReal

variable {Ω : Type} {m n q h k v : Nat} {P : Suite} (fill : P.SK)
    (p : Veil.Plan (User m)) (pos : 0 < v) (le : v ≤ k)
    (cap : ∀ d x, min (p d x).value k ≤ v)
include pos le cap

theorem event (D : Data (User m) Ω P n) (f : Transform Ω n) (B : Ω → Player P n m)
    (bit : Bool) :
    D.derivedEvent f (fun x ↦ Veil.guard p k (Redact.overlay fill k (B x))) v bit =
      D.derivedEvent f (fun x ↦ Redact.player fill p (B x)) k bit := by
  ext ω
  exact (restore D f ω (fun _ ↦ bit) p (B ω.1) fill pos le cap).paid

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S
      (fun ids ↦ Veil.guard p k (Redact.overlay fill k (A ids))) v =
      Derived.rate hh K e enc decode S (fun ids ↦ Redact.player fill p (A ids)) k := by
  funext b
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event fill p pos le cap (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) b)

theorem raw_rate (q : Nat) (A : Player P n m) :
    Plain.rate (q := q) hh K e S (Veil.guard p k (Redact.overlay fill k A)) v =
      Plain.rate (q := q) hh K e S (Redact.player fill p A) k := by
  funext b
  have eq := event fill p pos le cap (generate m q h hh K e) Data.unchanged (fun _ ↦ A) b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
