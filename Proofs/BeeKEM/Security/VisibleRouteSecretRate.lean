module

public import Proofs.BeeKEM.Security.VisibleRouteSecretRun
public import Proofs.BeeKEM.Security.VisibleRouteStages

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open Agreement IdealSecret SingleChallenge Batch.Path MeasureTheory

variable {P : Suite} {Ω : Type} {m q n h j d a : Nat}

theorem restore {s : Strategy (User m) (Response (User m) P n)} (fill : P.SK)
    (ok : s.Within j) (room : d+j ≤ q) : adapt fill (q * (m+1)) d s = s := by
  induction s generalizing d j with
  | stop => rfl
  | ask r next ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      have lt : d < q := by omega
      have same (y : Response (User m) P n) : reply fill (q * (m+1)) d r y = y := by
        cases r with
        | compromise =>
          rcases y with y|_
          · cases y <;> simp [reply,Prefix.index_lt lt]
          · rfl
        | _ => rfl
      rw [adapt]
      congr 1
      funext y
      rw [same]
      exact ih y (ok y) (by omega)

theorem finish (fill : P.SK) {A : Player P n m} (ok : Game.QueryBound A q) :
    player fill (q * (m+1)) A = A :=
  funext fun y ↦ restore fill (ok y) (Nat.zero_add q).le

variable (fill : P.SK) (a : Nat)

theorem event (D : Data (User m) Ω P n) (f : Transform Ω n) (B : Ω → Player P n m)
    (k : Nat) (bit : Bool) :
    D.derivedEvent f (fun x ↦ Prefix.run a (Redact.overlay fill k (B x))) k bit =
      D.derivedEvent f (fun x ↦ player fill a (B x)) k bit := by
  ext ω
  exact score fill a D f k ω (fun _ ↦ bit) (B ω.1) true

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q)
    (k : Nat) :
    Derived.rate hh K e enc decode S (fun ids ↦ Prefix.run a (Redact.overlay fill k (A ids))) k =
      Derived.rate hh K e enc decode S (fun ids ↦ player fill a (A ids)) k := by
  funext b
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event fill a (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k b)

theorem raw_rate (q : Nat) (A : Player P n m) (k : Nat) :
    Plain.rate (q := q) hh K e S (Prefix.run a (Redact.overlay fill k A)) k =
      Plain.rate (q := q) hh K e S (player fill a A) k := by
  funext b
  have eq := event fill a (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
