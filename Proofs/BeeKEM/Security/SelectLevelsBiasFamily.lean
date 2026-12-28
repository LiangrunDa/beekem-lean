module

public import Proofs.BeeKEM.Security.SelectLevelsBiasRate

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

open Neighborhood (Coord radix)

structure Budgeted (q R : Nat → Nat) where
  bias : Nat → Nat
  enough : ∀ z, q z - 1 ≤ bias z * R z
  poly : PolyBound (fun z ↦ Biased.factor (bias z) (R z))

namespace Budgeted
variable {R : Nat → Nat} (D : Budgeted q R) (m : Nat → Nat)

def size (z : Nat) :=
  Biased.width (Fintype.card (Coord (m z) (q z))) (D.bias z) (R z)

def count (z : Nat) := radix (m z) (q z) * D.size m z

variable {m}

theorem size_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (D.size m) := by
  have pc : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin]
    exact (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  exact D.poly.mul (((PolyBound.const 2).mul pc).add (PolyBound.const 1))

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (D.count m) :=
  let one := PolyBound.const 1
  (((pm.add one).add (pq.add one)).add one).mul (D.size_poly pm pq)

variable (m)

noncomputable def array (z : Nat) : CoveringArray.Table (Coord (m z) (q z)) (D.size m z) :=
  Classical.choose (Biased.exists_table _ (D.bias z) (R z))

theorem covers (z : Nat) : Biased.Covers (D.bias z) (R z) (D.array m z) :=
  Classical.choose_spec (Biased.exists_table _ (D.bias z) (R z))

variable {m} (d : Target.Selectors m q)

noncomputable def plans : Plans m q (fun z ↦ D.count m z + 1) :=
  fun z k ↦ (Biased.board (D.array m z)).groups (R z) k (d z).2.2.1 (height q z)

noncomputable def code : Classifiers (D.plans d) :=
  fun z k ↦ (Biased.board (D.array m z)).classifier (R z) k (d z).2.2.1 (height q z)

theorem cheap (pm : PolyBound m) (pq : PolyBound q) : Cheap (D.code d) :=
  ⟨_,(Biased.Board.search_poly pm pq (D.count_poly pm pq)).add (PolyBound.const 4),
    fun z k _ ↦ (Biased.board (D.array m z)).within (R z) k (d z).2.2.1 (height q z)⟩

theorem deep : Deep (D.plans d) (height q) d :=
  fun z k _ _ ↦ (Biased.board (D.array m z)).deep (R z) k (d z).2.2.1 (height q z)

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
