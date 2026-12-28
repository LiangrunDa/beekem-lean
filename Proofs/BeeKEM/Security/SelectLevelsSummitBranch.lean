module

public import Proofs.BeeKEM.Security.SelectLevelsSummitSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (k : Nat)
    (p : Veto.Check (User m) (Response (User m) P n) σ) (a : Slot q)

theorem flex_split (enc : P.DK → Bits n) (decode : Bits n → P.SK) (T : Actor.Tagged P m n q σ) :
    diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part (a.val+1) (Actor.select T ids)) k) =
    diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part (a.val+1) (Actor.select (Veto.tagged p true T) ids)) k) +
    diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part (a.val+1) (Actor.select (Veto.tagged p false T) ids)) k) := by
  apply Veto.difference
  intro b
  exact branch_mass (generate m q h hh K e) (Derived.transform enc decode) k
    (fun x ↦ (T (Derived.tags x)).value) p b a (law (draws S m q h) (uniform n))

theorem raw_split (A : Actor.Code P m n σ) :
    diff (Plain.rate (q := q) hh K e S (part (a.val+1) (A.player (q+1))) k) =
    diff (Plain.rate (q := q) hh K e S
      (part (a.val+1) ((Veto.machine A p true).player (q+1))) k) +
    diff (Plain.rate (q := q) hh K e S
      (part (a.val+1) ((Veto.machine A p false).player (q+1))) k) := by
  apply Veto.difference
  intro b
  have eq := branch_mass (generate m q h hh K e) Data.unchanged k
    (fun _ ↦ A) p b a (law (draws S m q h) (uniform n))
  unfold branch event Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
