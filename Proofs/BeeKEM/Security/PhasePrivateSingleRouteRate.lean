module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRouteLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

namespace Plan

variable {U R X I V : Type} (F : Plan U R X I) [DecidableEq I]

def lift (V : Type) : Plan U (Tag.Reply V R) X I where
  boot y := F.boot y.2
  step x r y := F.step x r y.2
  key := F.key

theorem lift_guard (i : I) (x : X) (a : Strategy U R) :
    ((F.lift V).policy i).guard false x (Tag.up a) =
      Tag.up ((F.policy i).guard false x a) := by
  induction a generalizing x with
  | stop => rfl
  | ask r next ih =>
    rw [Tag.up,Live.Monitor.Policy.guard,Live.Monitor.Policy.guard]
    change (if ((F.policy i).allow x r).value then _ else _) = _
    split
    · rw [Tag.up]
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih y.2 _)
    · rfl

theorem lift_trim (i : I) (A : V → Game.Player U R) :
    (F.lift V).trim i (Tag.compile A) = Tag.compile (fun v ↦ F.trim i (A v)) := by
  funext y
  rcases y with ⟨_|v,y⟩
  · rfl
  · exact F.lift_guard i _ _

omit [DecidableEq I] in
theorem up {c : Nat} {a : Strategy U R} (ok : Single.Within a c) :
    Single.Within (Tag.up (V := V) a) c := by
  induction a generalizing c with
  | stop => trivial
  | ask r next ih =>
    rw [Single.Within] at ok
    rw [Tag.up,Single.Within]
    exact ⟨ok.1,fun y ↦ ih y.2 (ok.2 y.2)⟩

omit [DecidableEq I] in
theorem tagged_once {A : V → Game.Player U R} (ok : ∀ v, Once (A v)) :
    Once (Tag.compile A) := by
  rintro ⟨_|v,y⟩
  · trivial
  · exact up (ok v y)

variable {P : Suite} {n m q h : Nat}
    (D : Plan (User m) (Controller.Reply n (Reply (User m) P)) X I) [Fintype I]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (k : Nat)

theorem raw_rate (A : Wide.Player P n m) (one : Once A) (q : Nat) :
    diff (Plain.rate (q := q) hh K e S A k) =
      ∑ i, diff (Plain.rate (q := q) hh K e S (D.trim i A) k) := by
  let G := (generate m q h hh K e).controller.source
  let μ := law (draws S m q h) (uniform n)
  exact D.probability G.game k μ A one (fun _ _ ↦ G.measurable_accept _ _ _ _)

theorem flex_rate (A : Derived.Tagged P n m q) (one : ∀ t, Once (A t))
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) :
    diff (Derived.rate hh K e enc decode S A k) =
      ∑ i, diff (Derived.rate hh K e enc decode S (fun t ↦ D.trim i (A t)) k) := by
  let G := ((generate m q h hh K e).derived (Derived.transform enc decode)).tagged Derived.tags
  let μ := law (draws S m q h) (uniform n)
  have eq := (D.lift _).probability G.game k μ (Tag.compile A) (tagged_once one)
    (fun _ _ ↦ G.measurable_accept _ _ _ _)
  simp only [G,Game.outputProb,lift_trim,Source.compiled_run] at eq
  exact eq

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
