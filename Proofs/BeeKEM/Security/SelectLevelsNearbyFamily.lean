module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyRate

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

open Replay.Nearby (Deck)
open Replay.Mixed (Seed)
open Replay.Nearby (deck rich colorCount Colors colors_exist)

structure EditBudget (q R : Nat → Nat) where
  mask : Budgeted q R
  colors : PolyBound (fun z ↦ (height q z)^(R z))

structure References (m q : Nat → Nat) where
  width : Nat → Nat
  poly : PolyBound width
  table : ∀ z, Nat → Fin (width z) → Seed (m z) (q z) (height q z)

structure Threshold (R : Nat → Nat) where
  val : Nat → Nat → Nat
  le : ∀ z k, val z k ≤ R z

variable {R : Nat → Nat}

def Threshold.full (R : Nat → Nat) : Threshold R := ⟨fun z _ ↦ R z,fun _ _ ↦ le_rfl⟩

def References.pending (C : References m q) (r : Threshold R) (d : Target.Selectors m q)
    (z k : Nat) : Transcript (User (m z)) → Prop :=
  Replay.Nearby.pending (C.table z k) k (r.val z k) (d z).2.2.1

namespace EditBudget

variable (D : EditBudget q R) (C : References m q) (r : Threshold R) (d : Target.Selectors m q)

def count (z : Nat) :=
  C.width z * (D.mask.size m z * colorCount (q z) (height q z) (R z))

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (D.count C) :=
  C.poly.mul ((D.mask.size_poly pm pq).mul (Replay.Nearby.colors_poly pq (poly_height pq) D.colors))

noncomputable def book (z k : Nat) : Deck (m z) (q z) (height q z) (D.count C z) :=
  deck (C.table z k) (D.mask.array m z)
    (Classical.choose (colors_exist (q z) (Varying.positive q z) (R z)))

theorem rich_at (z k : Nat) : (D.book C z k).Rich (C.table z k) (r.val z k) :=
  Deck.Rich.shrink (C.table z k) (rich (C.table z k) _ _ (Varying.positive q z) (D.mask.covers m z)
    (Classical.choose_spec (colors_exist (q z) (Varying.positive q z) (R z)))
    (D.mask.enough z)) (r.le z k)

noncomputable def plans : Plans m q (fun z ↦ D.count C z + 1) :=
  fun z k ↦ (D.book C z k).groups (Varying.positive q z) k (r.val z k) (d z).2.2.1

noncomputable def code : Classifiers (D.plans C r d) :=
  fun z k ↦ (D.book C z k).classifier (Varying.positive q z) k (r.val z k) (d z).2.2.1

theorem cheap (pm : PolyBound m) (pq : PolyBound q) : Cheap (D.code C r d) :=
  let pn := Wide.Correct.count_poly pm pq (poly_height pq)
  ⟨_,(Deck.fee_poly pq pn (D.count_poly C pm pq)).add (PolyBound.const 4),
    fun z k _ ↦ (D.book C z k).within (Varying.positive q z) k (r.val z k) (d z).2.2.1⟩

theorem deep : Deep (D.plans C r d) (height q) d :=
  fun z k _ _ ↦ (D.book C z k).deep (Varying.positive q z) k (r.val z k) (d z).2.2.1

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
