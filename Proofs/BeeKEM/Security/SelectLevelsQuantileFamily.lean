module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileCosts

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

namespace Admission

open Replay.Mixed (Seed)
open Neighborhood (Coord)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {C : References m q}

open Intervals (Adjustable Balanced premium)
open Replay.Nearby (colorCount colors_exist)

def AffordableOn (C : References m q) (R : Nat → Nat)
    (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧ Payable C B R d p

def AdjustableOn (C : References m q) (R : Nat → Nat)
    (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
      Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
        Adjustable (C.table z k) (B z) k (R z) (d z).2.2.1 t

def BalancedOn (C : References m q) (R : Nat → Nat)
    (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
      Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
        Balanced (C.table z k) (B z) k (R z) (d z).2.2.1 t

theorem BalancedOn.adjustable (ok : BalancedOn C R d p) : AdjustableOn C R d p := by
  obtain ⟨_,poly,pos,all⟩ := ok
  exact ⟨_,poly,pos,fun z k hk le t need ↦ (all z k hk le t need).adjustable⟩

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

theorem AdjustableOn.zero (ok : AdjustableOn C (fun _ ↦ 0) d p) :
    AffordableOn C (fun _ ↦ 0) d p := by
  obtain ⟨_,poly,pos,all⟩ := ok
  exact ⟨_,pow_poly poly 32,fun z ↦ pow_pos (pos z) _,
    fun z k hk le t need ↦ (all z k hk le t need).zero need.2.1⟩

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem premium_poly {B W : Nat → Nat} (pw : PolyBound W) (pb : PolyBound B) :
    PolyBound (fun z ↦ premium (m z) (q z) (W z) (B z)) := by
  have cols : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin]
    exact (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  exact pw.mul ((cols.add (PolyBound.const 1)).mul ((PolyBound.const 4).mul (pow_poly pb 4)))

theorem AffordableOn.balanced (ok : AffordableOn C R d p) : BalancedOn C R d p := by
  obtain ⟨_,poly,_,all⟩ := ok
  refine ⟨_,(premium_poly pm pq C.poly poly).add (PolyBound.const 1),
    fun _ ↦ Nat.succ_pos _,fun z k hk le t need ↦ ?_⟩
  exact (Intervals.balanced_of_bill (Varying.positive q z) (all z k hk le t need)).mono
    (Nat.le_succ _)

theorem AdjustableOn.edits (D : EditBudget q R) (ok : AdjustableOn C R d p) :
    AffordableOn C R d p := by
  obtain ⟨_,poly,_,all⟩ := ok
  have cost := (D.mask.size_poly pm pq).mul
    (Replay.Nearby.colors_poly pq (poly_height pq) D.colors)
  refine ⟨_,(pow_poly (poly.mul cost) 32).add (PolyBound.const 1),
    fun _ ↦ Nat.succ_pos _,fun z k hk le t need ↦ ?_⟩
  obtain ⟨a,paid⟩ := (all z k hk le t need).edits need.2.1 need.2.2.1 (D.mask.covers m z)
    (Classical.choose_spec (colors_exist (q z) (Varying.positive q z) (R z))) (D.mask.enough z)
  exact ⟨a,paid.mono (Nat.le_succ _)⟩

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
