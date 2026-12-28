module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunOld

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive.Ordinal (issued_le)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}

open TracePlan (stale extra LocalPeers)
open LeafChoice (exposed)
open Online.Adaptive.Ordinal (author)

def billed (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (stale hh i t).toRight.filter fun j ↦ author t j ∈ affected q k t

theorem price_billed (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t ≤ (affected q k t).card + (billed hh k i t).card := by
  have sub : keys (want hh i t) (forbidden q k t) ⊆
      (affected q k t).image (fun b ↦ (b,0)) ∪ (billed hh k i t).image (stamp t) := by
    rintro ⟨b,l⟩ mem
    have job := mem_keys.mp mem
    have active : b ∈ affected q k t := mem_affected.mpr (jobs_ne.mp ⟨l,job⟩)
    rcases Nat.eq_zero_or_pos l with rfl|pos
    · exact mem_union_left _ (mem_image_of_mem _ active)
    obtain ⟨j,hj,eq⟩ := mem_image.mp (old_job run hit job pos)
    have auth : author t j = b := congrArg Prod.fst eq
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,auth.symm ▸ active⟩,eq⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem price_stale (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t ≤ (affected q k t).card + (stale hh i t).toRight.card :=
  (price_billed run hit).trans (Nat.add_le_add_left (card_filter_le ..) _)

theorem price_extra (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t ≤ (affected q k t).card + (extra hh i t).toRight.card :=
  (price_stale run hit).trans (Nat.add_le_add_left (card_le_card (run.stale_extra hit.2.2)) _)

theorem price_local (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) : price hh k i t = (affected q k t).card := by
  have le := price_extra run hit
  have no : (extra hh i t).toRight = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j mem
    have e := mem_toRight.mp mem
    rw [run.local_extra hit.2.2 vis] at e
    exact notMem_empty _ e
  rw [no,card_empty,Nat.add_zero] at le
  exact le_antisymm le (price_ge ..)

theorem local_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) : price hh k i t ≤ (exposed t).card := by
  rw [price_local run hit vis]
  exact card_le_card (affected_subset ..)

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
