module

public import Proofs.BeeKEM.Security.SelectLevelsDensityRich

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

theorem length_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ Density.length (m z) (q z) (h z)) := by
  let one := PolyBound.const 1
  have addr : PolyBound (fun z ↦ Fintype.card (Address (m z) (q z) (h z))) := by
    simp only [Address,User,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have rows := (pq.add one).mul ph
    exact (pm.add one).add (rows.add rows)
  have cols : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin]
    exact (pm.add one).add (pq.add one)
  exact (addr.add (addr.mul addr)).add ((pq.add one).add (cols.add (cols.add one)))

theorem bits_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ Density.bits (m z) (q z) (h z)) :=
  ((pm.add (PolyBound.const 1)).add (ph.mul (pq.add (PolyBound.const 1)))).add (PolyBound.const 1)

theorem width_poly {B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) : PolyBound (fun z ↦ Density.width (m z) (q z) (h z) (B z)) :=
  (((PolyBound.const 8).mul pb).mul (length_poly pm pq ph)).add (pb.mul (bits_poly pm pq ph))

def All (C : References m q) (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Density.Works (C.table z k)
    (Varying.positive q z) k (R z) (d z).2.2.1 (p z k)

def Listed (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ C : References m q, All C R d p

def Batched (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Density.Pack (Varying.positive q z) k (R z) (B z) (d z).2.2.1 (p z k)

def Distributed (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ (∀ z, 0 < B z) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Density.Rich (Varying.positive q z) k (R z) (B z) (d z).2.2.1 (p z k)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m}

theorem listed_of_width {W : Nat → Nat} (poly : PolyBound W)
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ F : Fin (W z) → Seed (m z) (q z) (height q z),
      Density.Works F (Varying.positive q z) k (R z) (d z).2.2.1 (p z k)) :
    Listed R d p := by
  have atWindow (z k) : ∃ F : Fin (W z) → Seed (m z) (q z) (height q z),
      1 ≤ k → k ≤ q z+2 → Density.Works F (Varying.positive q z) k (R z) (d z).2.2.1 (p z k) := by
    by_cases active : 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨F,all⟩ := ok z k active.1 active.2
      exact ⟨F,fun _ _ ↦ all⟩
    exact ⟨fun _ ↦ Replay.Nearby.blank _ _ _,fun pos le ↦ (active ⟨pos,le⟩).elim⟩
  choose table works using atWindow
  exact ⟨⟨W,poly,table⟩,works⟩

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
