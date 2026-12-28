module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Labeling Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

variable (C : Plan m q B W) (k : Nat) (X : Fin t → Trace m)

def Trained : Prop :=
  (C.field.data (clean q k ∘ X) (C.label k t (clean q k ∘ X)) (Common.all m)).WalletPairs k

theorem pair {a b : Fin t} (ok : Trained C k X)
    (keep : possible q k (X a) = true) (eq : label C k t X b = label C k t X a) :
    (C.field.data X (label C k t X) (Common.all m)).CompatibleWith k a b := by
  rw [label,label,ite_eq_left keep] at eq
  split at eq
  next other =>
    have safe := ok a b (Fin.castSucc_injective _ eq)
    simpa only [Labeling.CompatibleWith,Labeling.view,Labeling.need,Pack.Feature.data,
      Function.comp_apply,clean,keep,other,↓reduceIte] using safe
  next => exact (Fin.castSucc_ne_last _ eq.symm).elim

theorem between {a : Fin t} (ok : Trained C k X) (keep : possible q k (X a) = true) :
    Between C.field k (C.field.data X (label C k t X) (Common.all m)).unionTable
      (label C k t X a) (X a) := by
  let S := C.field.data X (label C k t X) (Common.all m)
  refine ⟨fun u hit ↦ (S.union_initial _ _).mpr ⟨a,rfl,hit⟩,
    fun j hit ↦ (S.union_row _ _ _).mpr ⟨a,rfl,rfl,hit⟩,?_⟩
  intro x z leak
  constructor
  · intro select
    obtain ⟨b,group,yes⟩ := (S.union_initial _ _).mp select
    exact (pair C k X (b := b) ok keep group x z leak).1 yes
  intro j select
  obtain ⟨b,group,view,yes⟩ := (S.union_row _ _ _).mp select
  exact (pair C k X (b := b) ok keep group x z leak).2 j yes view

open Joint (Pair combine)

def reject (F : Feature m q W) (k : Nat) (a : Code m q B W) : Set (Pair m) :=
  {v | ∃ b, Game.Accept k true (v b) ∧ possible q k (v b) = true ∧
    ¬∃ i, Between F k (decode a) i (v b)}

def Ready (C : Plan m q B W) (k t : Nat) (good : Set (Pair m)) : Prop :=
  ∀ Y : Fin t → Pair m, (∀ i, Y i ∈ good) → Trained C k (combine k Y)

theorem passes {Y : Fin t → Pair m} (ok : Trained C k (combine k Y)) (j : Fin t) :
    Y j ∉ reject C.field k (code (plan C) k Y) := by
  rintro ⟨b,win,keep,miss⟩
  obtain ⟨a,eq⟩ := Joint.pair_mem k Y j b
  rw [Joint.screen_eq k win] at eq
  apply miss
  rw [← eq] at keep ⊢
  exact ⟨_,(between_iff k).mpr (between C k (combine k Y) ok keep)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
