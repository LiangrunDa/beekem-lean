module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampFrontier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan
open Common.Pack (Labeling)
open Online

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

open Cuts (Full price initial held)

noncomputable def quoteCost (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (usable k i t).toLeft (LeafChoice.blocked k t) *
    Separator.fee ((usable k i t).toRight.erase i) (held k i t)

def Paid (k L : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  quoteCost k i t ≤ L ∨ ∃ r : Nat, (usable k i t).card ≤ r+1 ∧ (q+1)^r ≤ L

theorem paid_of_size (size : (usable k i t).card ≤ r+1) : Paid k ((q+1)^r) i t :=
  .inr ⟨r,size,le_rfl⟩

variable (run : Replay.RealLog q hh k t)
include run

theorem Ranked.paid (up : IsUpdate t.log (i.val+1)) (order : Ranked i t n)
    (size : (members i t).card * 2^n ≤ r+1) : Paid k ((q+1)^r) i t :=
  paid_of_size ((card_le_card usable_subset).trans ((order.card run up).trans size))

theorem one_paid (up : IsUpdate t.log (i.val+1)) (vis : ∀ y, y ≠ x → SeesMember i t y)
    (size : (members i t).card + ((roster i t).toRight.erase i).card ≤ r+1) :
    Paid k ((q+1)^r) i t :=
  paid_of_size ((card_le_card usable_subset).trans ((one_card run up vis).trans size))

variable (hit : Screen.Accept k i.val t) {L : Nat}
include hit

theorem price_le (full : Full hh k i t) : price hh k i t ≤ quoteCost k i t := by
  have sub := (full_usable run hit).mp full
  refine Nat.mul_le_mul (LayerCuts.fee_mono ?_ (Subset.refl _))
    (LayerCuts.fee_mono ?_ (Subset.refl _))
  · intro x hx
    exact mem_toLeft.mpr (sub (mem_toLeft.mp hx))
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨ne,mem_toRight.mpr (sub (mem_toRight.mp mem))⟩

theorem Paid.bound (paid : Paid k L i t) (full : Full hh k i t) : price hh k i t ≤ L := by
  rcases paid with low|⟨r,size,le⟩
  · exact (price_le run hit full).trans low
  have sub := (full_usable run hit).mp full
  have len : (initial hh i t).card + (Cuts.old hh i t).card ≤ r :=
    Nat.le_of_succ_le_succ (Cuts.coords_card.trans_le ((card_le_card sub).trans size))
  have small : Cuts.edits hh k i t ≤ r :=
    (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans len
  exact (Cuts.edits_bound run hit full).trans ((Nat.pow_le_pow_right (Nat.succ_pos _) small).trans le)

theorem Paid.light (paid : Paid k L i t) :
    Full hh k i t ∧ price hh k i t ≤ L ↔
      InitialClear k i t ∧ Disjoint (frontier k i t) (extra hh i t) := by
  rw [← frontier_iff run hit]
  exact ⟨And.left,fun full ↦ ⟨full,paid.bound run hit full⟩⟩

theorem Paid.empty (paid : Paid k L i t) (empty : frontier k i t = ∅) :
    Full hh k i t ∧ price hh k i t ≤ L ↔ InitialClear k i t := by
  simp [paid.light run hit,empty]

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
