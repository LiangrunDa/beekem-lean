module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalTrace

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

variable {B W : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem interval_width_poly (ph : PolyBound h) (pW : PolyBound W) (pB : PolyBound B) :
    PolyBound (fun z ↦ Intervals.width (m z) (q z) (h z) (W z) (B z)) := by
  have cols : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin]
    exact (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  have cost := (PolyBound.const 4).mul (Phase.Learning.BatchFit.Many.Meter.pow_poly pB 4)
  exact (cols.add (PolyBound.const 1)).mul ((pW.mul cost).mul (length_poly pm pq ph))

noncomputable def thicken (pm : PolyBound m) (pq : PolyBound q)
    (C : References m q) (pB : PolyBound B) (pos : ∀ z, 0 < B z) : References m q :=
  ⟨_,interval_width_poly pm pq (poly_height pq) C.poly pB,
    fun z k ↦ Intervals.book (Varying.positive q z) (C.table z k) (B z) (pos z)⟩

def Payable (C : References m q) (B R : Nat → Nat) (d : Target.Selectors m q)
    (p : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
    Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
      ∃ a, Intervals.Affordable (C.table z k a) (B z) k (R z) (d z).2.2.1 t

theorem all_of_bill (pB : PolyBound B) (pos : ∀ z, 0 < B z) (pay : Payable C B R d p) :
    All (thicken pm pq C pB pos) R d p :=
  fun z k hk le t need ↦ Intervals.book_covers (Varying.positive q z) (C.table z k) (B z)
    (pos z) _ _ _ _ (pay z k hk le t need)

theorem common_of_bill (D : EditBudget q R) (pB : PolyBound B) (pos : ∀ z, 0 < B z)
    (pay : Payable C B R d p) : Common d p :=
  (paid_iff pm pq D).mpr ⟨_,all_of_bill pm pq pB pos pay⟩

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
