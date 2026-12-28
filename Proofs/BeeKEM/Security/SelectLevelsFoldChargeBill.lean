module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Timing (counter)
open Turns (atSlot want bans needs)
open TracePlan (required)
open LeafChoice (exposed)

variable {hh : 0 < h} {k l r e : Nat} {i j : Slot q} {t : Transcript (User m)}
    {b c : User m} {s v : View}

open Repair (units charge expense wrong key_iff sum_keys restrictTo extend no_sentinel)
open Online.Adaptive (Policy)

theorem charge_raised (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (E : Finset (User m)) :
    charge E (want hh i t) (bans k t) ≤ E.card + (raised E hh k i t).card := by
  rw [← sum_keys (roof_le run hit)]
  have sub : keys (restrictTo E (want hh i t)) (extend q E (bans k t)) ⊆
      E.image (fun b ↦ (b,0)) ∪ raised E hh k i t := by
    rintro ⟨b,l⟩ mem
    obtain ⟨active,job⟩ := key_iff.mp mem
    rcases Nat.eq_zero_or_pos l with rfl|pos
    · exact mem_union_left _ (mem_image_of_mem _ active)
    have gap : l ∈ gaps (want hh i t b) (insert (q+2) (bans k t b)) :=
      mem_image.mpr ((job_cases job).resolve_right fun eq ↦ pos.ne' eq.1)
    rw [no_sentinel (roof_le run hit b)] at gap
    refine mem_union_right _ (mem_filter.mpr ⟨mem_keys.mpr ?_,active,pos⟩)
    exact (mem_image.mp gap).elim fun _ ⟨h,e⟩ ↦ e ▸ has_job h
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))

theorem price_charge (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t = charge (affected q k t) (want hh i t) (bans k t) := by
  rw [price,← sum_keys (roof_le run hit)]
  apply congrArg Finset.card
  ext ⟨b,l⟩
  rw [mem_keys,key_iff,mem_affected,forbidden_eq run]
  by_cases yes : (bans k t b).Nonempty
  · rw [and_iff_right yes,jobs,jobs,no_sentinel (roof_le run hit b)]
    rw [image_const yes,image_const (insert_nonempty _ _)]
  exact iff_of_false (fun job ↦ yes (jobs_ne.mp ⟨_,job⟩)) fun both ↦ yes both.1

theorem charge_history (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (E : Finset (User m)) :
    charge E (want hh i t) (bans k t) ≤ E.card + (history E i t).card / (k+1) :=
  (charge_raised run hit E).trans (Nat.add_le_add_left
    ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (raised_mul run hit full E)) _)

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
