module

public import Proofs.BeeKEM.Security.SelectLevelsReplayRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

structure ReplayMenu (m q : Nat → Nat) where
  rows : Nat → Nat
  width : Nat → Nat
  cheapRows : PolyBound rows
  cheapWidth : PolyBound width
  entry : ∀ z, Nat → Slot (q z) → Replay.Directory (m z) (q z) (height q z) (rows z) (width z)
  ready : ∀ z k i, (entry z k i).Deep i

namespace ReplayMenu

variable (C : ReplayMenu m q) (d : Target.Selectors m q)

def plans : Plans m q (fun z ↦ C.rows z+1) :=
  fun z k ↦ (C.entry z k (d z).2.2.1).groups (Varying.positive q z) k

def code : Classifiers (C.plans d) :=
  fun z k ↦ (C.entry z k (d z).2.2.1).classifier (Varying.positive q z) k

theorem cheap (pm : PolyBound m) (pq : PolyBound q) : Cheap (C.code d) :=
  let n := Wide.Correct.count_poly pm pq (poly_height pq)
  ⟨_,(Replay.search_poly pq n C.cheapRows C.cheapWidth).add (PolyBound.const 4),
    fun z k _ ↦ (C.entry z k (d z).2.2.1).within (Varying.positive q z) k⟩

theorem deep : Deep (C.plans d) (height q) d :=
  fun z k _ _ ↦ (C.entry z k (d z).2.2.1).deep (Varying.positive q z) k _ (C.ready z k _)

def refusal (z k : Nat) : Transcript (User (m z)) → Prop :=
  (C.entry z k (d z).2.2.1).rejected (Varying.positive q z) k (d z).2.2.1

def Separate : Prop :=
  ∀ z k i, ∃ b, (C.entry z k i).models b = Evidence.separate (m z) (q z) (height q z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Setup P bits)

def Accurate : Prop :=
  UniformSmall (fun z k ↦ (C.entry z (clipped q z k) (d z).2.2.1).loss (S.S z))

theorem accurate_of_sparse [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    (pm : PolyBound m) (pq : PolyBound q) (sparse : Sparse S) (has : C.Separate) :
    C.Accurate d S :=
  (repeats_small S pm pq (poly_height pq) sparse).mono fun z k _ ↦
    (C.entry z (clipped q z k) (d z).2.2.1).loss_le (S.S z) (has _ _ _)

end ReplayMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
