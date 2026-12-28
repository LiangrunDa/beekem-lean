module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open scoped Finset

namespace TracePlan

variable {i : Slot q} {t : Transcript (User m)} {j : Nat} {x : User m} {a : Coord m q}

def Alert (i : Slot q) (t : Transcript (User m)) (j : Nat) (x : User m) : Prop :=
  let s := t.dag.atEvent (i.val+1)
  j ∈ s ∧ ∃ u, Roster.eventAt t.log j = some (.update u) ∧ u ≠ x ∧
    Roster.active t.dag t.log j x = true ∧
    ∃ b ∈ s, b < j ∧ joins t b ≠ some u ∧ leaves t b ≠ some u ∧
      changed t s j b ∧ affects t x j b ∧ b ∉ t.dag.past j

noncomputable def alerts (i : Slot q) (t : Transcript (User m)) : Finset (Nat × User m) := by
  classical
  exact ((t.dag.atEvent (i.val+1)) ×ˢ univ).filter fun z ↦ Alert i t z.1 z.2

def atSend (q : Nat) (t : Transcript (User m)) (z : Nat × User m) : Coord m q :=
  coordinate q z.2 ((Roster.source t.dag t.log z.1 z.2).getD none)

noncomputable def flagged (i : Slot q) (t : Transcript (User m)) :=
  (alerts i t).image (atSend q t) \ roster i t

theorem mem_alerts : (j,x) ∈ alerts i t ↔ Alert i t j x := by
  classical
  rw [alerts,mem_filter,mem_product]
  exact ⟨And.right,fun hit ↦ ⟨⟨hit.1,mem_univ _⟩,hit⟩⟩

theorem sees_member_alert : SeesMember i t x ↔ ∀ j, ¬ Alert i t j x := by
  constructor
  · rintro vis j ⟨hj,u,row,ne,active,b,hb,lt,add,rem,ch,aff,miss⟩
    exact miss (vis j hj u row ne active b hb lt add rem ch aff)
  intro no
  dsimp only [SeesMember]
  intro j hj u row ne active b hb lt add rem ch aff
  by_contra miss
  exact no j ⟨hj,u,row,ne,active,b,hb,lt,add,rem,ch,aff,miss⟩

theorem alerts_empty : alerts i t = ∅ ↔ LocalPeers i t := by
  constructor
  · intro empty x
    rw [sees_member_alert]
    intro j hit
    have mem := mem_alerts.mpr hit
    rw [empty] at mem
    exact notMem_empty _ mem
  intro vis
  apply eq_empty_of_forall_notMem
  rintro ⟨j,x⟩ mem
  exact (sees_member_alert.mp (vis x) j) (mem_alerts.mp mem)

theorem mem_flagged : a ∈ flagged i t ↔ a ∉ roster i t ∧
    ∃ j x, Alert i t j x ∧ atSend q t (j,x) = a := by
  rw [flagged,mem_sdiff,mem_image]
  constructor
  · rintro ⟨⟨⟨j,x⟩,inList,rfl⟩,no⟩
    exact ⟨no,j,x,mem_alerts.mp inList,rfl⟩
  rintro ⟨no,j,x,hit,rfl⟩
  exact ⟨⟨(j,x),mem_alerts.mpr hit,rfl⟩,no⟩

theorem flagged_le : (flagged i t).card ≤ (alerts i t).card :=
  (card_le_card sdiff_subset).trans card_image_le

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
