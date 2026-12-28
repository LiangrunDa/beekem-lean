module

public import Proofs.BeeKEM.PPT.Frontier.PathRun
public import Proofs.BeeKEM.PPT.Frontier.PathMeasure
public import Proofs.BeeKEM.PPT.Frontier.PathStable

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute.Secret (reply player adapt)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Paths

variable {U R Ω S : Type} {m n j k q : Nat} {P : Suite}

open MeasureTheory
open Lottery.Retry (mean_diff)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {r : Nat} {fill : P.SK}

theorem equal_rate (D : Data (User m) Ω P n) (f : Transform Ω n)
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ]
    (A : Fin r → Ω → Game.Player (User m) (Messages m P n))
    (pos : 0 < k) (a : Nat)
    (ok : ∀ ω : Coins Ω (Bits n), Balanced fill
      (fun j ↦ A j ω.1 (((D.derived f).game.init k ω).2))) :
    mean (fun j ↦ diff fun b ↦ μ.real (D.derivedEvent f (fun x ↦ player fill a (A j x)) k b)) =
    mean (fun j ↦ diff fun b ↦ μ.real (D.derivedEvent f (A j) k b)) := by
  rw [mean_diff,mean_diff]
  apply congrArg diff
  funext b
  apply mean_event_eq _ _ _ (fun _ ↦ D.derived_measurable ..) (fun _ ↦ D.derived_measurable ..)
  intro ω
  exact count_execute (f := f) (ω := ω) (w := fun _ ↦ b) (j := 0)
    (st := ((D.derived f).game.init k ω).1) (a := a) (d := 0)
    (D.empty_sourced _) pos (ok ω) (Game.Accept k true)

variable {h : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem tagged_rate (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit)
    (A : Fin r → Derived.Tagged P n m q) (pos : 0 < k) (a : Nat)
    (ok : ∀ ids y, Balanced fill (fun j ↦ A j ids y)) :
    mean (fun j ↦ diff (Derived.rate hh K e enc decode S
      (fun ids ↦ player fill a (A j ids)) k)) =
    mean (fun j ↦ diff (Derived.rate hh K e enc decode S (A j) k)) :=
  equal_rate (generate m q h hh K e) (Derived.transform enc decode)
    (law (draws S m q h) (uniform n)) (fun j x ↦ A j (Derived.tags x)) pos a
    (fun _ ↦ ok _ _)

theorem original_rate (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (q : Nat) (A : Fin r → Player P n m) (pos : 0 < k) (a : Nat)
    (ok : ∀ y, Balanced fill (fun j ↦ A j y)) :
    mean (fun j ↦ diff (Plain.rate (q := q) hh K e S (player fill a (A j)) k)) =
    mean (fun j ↦ diff (Plain.rate (q := q) hh K e S (A j) k)) := by
  have eq := equal_rate (generate m q h hh K e) Data.unchanged
    (law (draws S m q h) (uniform n)) (fun j _ ↦ A j) pos a (fun _ ↦ ok _)
  unfold Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
