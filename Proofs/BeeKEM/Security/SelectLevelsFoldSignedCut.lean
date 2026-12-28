module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

variable {f : Addr m q → Bool} {y : Transcript (User m)}

theorem trim (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Covers ((policy j f).atLog t) hh k i t) :
    i ≤ j ∧ Covers ((policy i f).atLog t) hh k i t := by
  change Covers (restrictMask (through m j) ((chart q (deny f)).policy.atLog t)) hh k i t at ok
  change _ ∧ Covers (restrictMask (through m i) ((chart q (deny f)).policy.atLog t)) hh k i t
  rw [Covers,outside run,subset_iff] at ok ⊢
  have le : i ≤ j := of_decide_eq_true (target_row ok.2.1)
  exact ⟨le,fun b r mem ↦ ok.1 b r
    (inter_subset_inter_left (demand_mono (through_le.mpr le)) mem),
    through_needed run hit.2.2,ok.2.2⟩

theorem some_cut (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (same : Storage.Many.Follows t y) :
    (∃ j : Slot q, Covers ((policy j f).atLog y) hh k i t) ↔
      ∀ a bit, request hh k i t a bit → f a = bit := by
  rw [← fit_iff run hit]
  simp only [← preserved same]
  exact ⟨fun ⟨_,ok⟩ ↦ (trim run hit ok).2,fun ok ↦ ⟨i,ok⟩⟩

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
