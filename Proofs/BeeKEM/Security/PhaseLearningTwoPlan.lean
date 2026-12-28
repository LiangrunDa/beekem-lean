module

public import Proofs.BeeKEM.Security.PhaseLearningBatchCompact
public import Proofs.BeeKEM.Security.PhaseLearningTwo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

namespace Two

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

open Greedy (Serves Fits allowed)

variable {F : Feature m q W} {pool : Set (Trace m)} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

def graph (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (a b : Fin n) :=
  BatchFit.edge F k (Y a) (Y b)

def label (F : Feature m q W) (k n : Nat) (Y : Fin n → Trace m) : Fin n → Fin 2 :=
  color n (graph F k Y)

def plan (F : Feature m q W) : Plan m q 2 W := ⟨by decide,F,label F⟩

theorem fit_iff {Y : Fin n → Trace m} (h : Helly F k pool) (inside : ∀ a, Y a ∈ pool) :
    Greedy.Fits F k Y (label F k n Y) ↔ ∃ d : Fin n → Fin 2, Greedy.Fits F k Y d := by
  refine ⟨fun pass ↦ ⟨_,pass⟩,?_⟩
  rintro ⟨d,pass⟩
  apply (h.fits_iff inside).mpr
  exact proper (edge := graph F k Y) (fun a b ↦ edge_symm ..)
    ⟨d,(h.fits_iff inside).mp pass⟩

theorem trains (h : Helly F k pool) (ok : Cover F k 2 pool) :
    Trains k (plan F) pool := by
  refine Greedy.trains_of_fit _ fun _ Y inside ↦ ?_
  exact (fit_iff h.allowed inside).mpr ((ok.allowed (by decide)).fit inside)

theorem trains_iff (h : Helly F k pool) (win : ∀ x ∈ pool, Game.Accept k true x) :
    Trains k (plan F) pool ↔ Cover F k 2 pool :=
  ⟨fun ok ↦ ok.cover win, trains h⟩

theorem colorable_iff (h : Helly F k pool) (win : ∀ x ∈ pool, Game.Accept k true x) :
    Trains k (plan F) pool ↔
      ∃ d : pool → Fin 2, ∀ a b : pool, BatchFit.edge F k a b = true → d a ≠ d b :=
  (trains_iff h win).trans h.cover_iff_color

theorem trains_of_keeps (keep : Joint.Keeps F pool) (ok : Cover F k 2 pool) :
    Trains k (plan F) pool := trains (helly_of_keeps keep) ok

end Two

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
