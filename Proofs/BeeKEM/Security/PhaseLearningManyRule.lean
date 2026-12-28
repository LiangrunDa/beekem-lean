module

public import Proofs.BeeKEM.Security.PhaseLearningBatchWitness
public import Proofs.BeeKEM.Security.PhaseLearningManyBudget
public import Proofs.BeeKEM.Security.PhaseLearningMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {r u : Nat} {pool : Set (Trace m)} {F : Feature m q W}

structure Rule (m q W : Nat) where
  field : Feature m q W
  edge : (k n : Nat) → (Fin n → Trace m) → Fin n → Fin n → Bool

variable (R : Rule m q W) (k r : Nat) (Y : Fin n → Trace m)

structure Task : Prop where
  symm : ∀ a b, R.edge k n Y a b = R.edge k n Y b a
  witness : ∃ c : Fin n → Fin (r+1), ∀ a b, R.edge k n Y a b = true → c a ≠ c b
  valid : ∀ B (c : Fin n → Fin B),
    (∀ a b, R.edge k n Y a b = true → c a ≠ c b) → Greedy.Fits R.field k Y c

def On (pool : Set (Trace m)) : Prop :=
  ∀ n (Y : Fin n → Trace m), (∀ a, Y a ∈ Greedy.allowed pool) → Task R k r Y

def plan (u : Nat) (pos : 0 < u) : Plan m q (width r u) W where
  pos := width_pos r pos
  field := R.field
  label k t v := color r u pos t (R.edge k t v)

def pairs (F : Feature m q W) : Rule m q W :=
  ⟨F,fun k _ v ↦ Two.graph F k v⟩

variable {R k r Y}

theorem Task.fits (ok : Task R k r Y) (pos : 0 < u) (bound : n ≤ u^(r+1)) :
    Greedy.Fits R.field k Y ((plan R r u pos).label k n Y) :=
  ok.valid _ _ (proper pos bound ok.symm ok.witness)

theorem On.works (ok : On R k r pool) (pos : 0 < u) (bound : t*2 ≤ u^(r+1)) :
    Diagonal.Works k (plan R r u pos) t {v | Joint.Eligible k pool v} := by
  intro v inside
  apply (Labeling.check_iff _ _).mpr
  have task := ok _ (combine k v) (fun a ↦ Greedy.screened (inside _ _))
  exact task.fits pos bound

theorem pairs_on (h : Helly F k pool) (cover : Cover F k (r+1) pool) :
    On (pairs F) k r pool := by
  intro n Y inside
  obtain ⟨d,clear⟩ := (cover.allowed (by omega)).fit inside
  exact ⟨fun _ _ ↦ edge_symm ..,
    ⟨d,(h.allowed.fits_iff inside).mp clear⟩,
    fun _ _ ↦ (h.allowed.fits_iff inside).mpr⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
