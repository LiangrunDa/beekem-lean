module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanBill

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Online Backtrack

noncomputable def cost (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (bill k i t).toLeft (LeafChoice.blocked k t) *
    Separator.fee (bill k i t).toRight (Cuts.held k i t)

def Fits (k L : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  cost k i t ≤ L ∨ ∃ r : Nat, (bill k i t).card ≤ r ∧ (q+1)^r ≤ L

theorem cost_le : cost k i t ≤ quoteCost k i t := by
  refine Nat.mul_le_mul (LayerCuts.fee_mono ?_ (Subset.refl _))
    (LayerCuts.fee_mono ?_ (Subset.refl _))
  · exact fun _ ha ↦ mem_toLeft.mpr (bill_sub (mem_toLeft.mp ha))
  intro j hj
  obtain ⟨ne,ok⟩ := mem_erase.mp (mem_inter.mp (mem_toRight.mp hj)).1
  exact mem_erase.mpr ⟨fun eq ↦ ne (congrArg Sum.inr eq),mem_toRight.mpr ok⟩

variable (run : Replay.RealLog q hh k t) {L : Nat}
include run

theorem fits_width (up : IsUpdate t.log (i.val+1)) (width : Width i t w r)
    (depth : (omissions i t).card ≤ d) :
    Fits k ((q+1)^allowance w r d) i t :=
  .inr ⟨_,bill_bound.trans (gathered_bound run up width depth),le_rfl⟩

variable (hit : Screen.Accept k i.val t)
include hit

theorem fits_of_paid (ok : InitialClear k i t) (paid : Paid k L i t) : Fits k L i t := by
  rcases paid with cheap|⟨d,len,le⟩
  · exact .inl (cost_le.trans cheap)
  have self := roster_allowed run hit ok (self_roster run hit.2.2)
  have card := (card_erase_add_one self).trans_le len
  exact .inr ⟨d,(card_le_card inter_subset_left).trans (Nat.le_of_succ_le_succ card),le⟩

theorem price_le (full : Cuts.Full hh k i t) : Cuts.price hh k i t ≤ cost k i t := by
  have sub := charged run hit full
  refine Nat.mul_le_mul (LayerCuts.fee_mono ?_ (Subset.refl _))
    (LayerCuts.fee_mono ?_ (Subset.refl _))
  · intro y hy
    exact mem_toLeft.mpr (sub (mem_erase.mpr ⟨by simp,mem_toLeft.mp hy⟩))
  intro j hj
  obtain ⟨ne,on⟩ := mem_erase.mp hj
  exact mem_toRight.mpr (sub (mem_erase.mpr
    ⟨fun eq ↦ ne (Sum.inr.inj eq),mem_toRight.mp on⟩))

theorem Fits.price (ok : Fits k L i t) (full : Cuts.Full hh k i t) : Cuts.price hh k i t ≤ L := by
  rcases ok with low|⟨r,size,le⟩
  · exact (price_le run hit full).trans low
  have small : Cuts.edits hh k i t ≤ r :=
    (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans
      ((coord_bound run hit full).trans size)
  exact (Cuts.edits_bound run hit full).trans ((Nat.pow_le_pow_right (Nat.succ_pos _) small).trans le)

theorem Fits.light (ok : Fits k L i t) (none : stop k i t = ∅) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t ≤ L ↔ InitialClear k i t := by
  rw [← empty run hit none]
  exact ⟨And.left,fun full ↦ ⟨full,ok.price run hit full⟩⟩

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
