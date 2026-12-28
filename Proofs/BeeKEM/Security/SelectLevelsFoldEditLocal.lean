module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same Chart same_slot)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {M : Mask m q} {C : Script m q R}

open TracePlan (stale LocalPeers)

def related (E : Finset (User m)) (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (stale hh i t).toRight.filter fun j ↦ author t j ∈ E

theorem charge_rows (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (E : Finset (User m)) (D : User m → Finset Nat) :
    charge E (want hh i t) D ≤ E.card + (related E hh i t).card := by
  rw [← sum_keys (roof_le run hit)]
  have sub : keys (restrictTo E (want hh i t)) (extend q E D) ⊆
      E.image (fun b ↦ (b,0)) ∪ (related E hh i t).image (stamp t) := by
    rintro ⟨b,l⟩ mem
    obtain ⟨active,job⟩ := key_iff.mp mem
    rcases Nat.eq_zero_or_pos l with rfl|pos
    · exact mem_union_left _ (mem_image_of_mem _ active)
    obtain ⟨j,hj,eq⟩ := mem_image.mp (old_job run hit job pos)
    have auth : author t j = b := congrArg Prod.fst eq
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,auth.symm ▸ active⟩,eq⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem local_charge (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) (E : Finset (User m)) (D : User m → Finset Nat) :
    charge E (want hh i t) D = E.card := by
  have no : related E hh i t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j mem
    have more := mem_toRight.mp (run.stale_extra hit.2.2 (mem_filter.mp mem).1)
    rw [run.local_extra hit.2.2 vis] at more
    exact notMem_empty _ more
  have le := charge_rows run hit E D
  rw [no,card_empty,Nat.add_zero] at le
  exact le_antisymm le (count_le ..)

theorem local_iff (R : Nat) (base : Policy m q) (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (vis : LocalPeers i t) :
    (∃ C : Script m q R, Covers ((replace C base).atLog t) hh k i t) ↔
      TracePlan.InitialClear k i t ∧ (wrong base hh k i t).card ≤ R := by
  rw [exact_expense R base run hit,expense,local_charge run hit vis,Online.Cuts.Full,
    run.local_full hit vis]

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
