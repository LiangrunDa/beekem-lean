module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictResult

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

open Neighborhood (Sub)
open Online

theorem demand_mono {N : Mask m q} (sub : Sub M N) :
    demand M t b ⊆ demand N t b := by
  intro r mem
  rcases mem_demand.mp mem with ⟨yes,rfl⟩|⟨j,yes,up,rfl⟩
  · exact mem_demand.mpr (.inl ⟨sub.1 b yes,rfl⟩)
  exact mem_demand.mpr (.inr ⟨j,sub.2 j yes,up,rfl⟩)

theorem report_mono {N : Mask m q} (sub : Sub M N) :
    reports M k t ⊆ reports N k t := by
  rintro ⟨b,s⟩ mem
  obtain ⟨leak,r,yes⟩ := mem_reports.mp mem
  exact mem_reports.mpr ⟨leak,r,inter_subset_inter_left (demand_mono sub) yes⟩

theorem through_le {i j : Slot q} : Sub (through m i) (through m j) ↔ i ≤ j := by
  constructor
  · intro less
    exact of_decide_eq_true (less.2 i (decide_eq_true (show i ≤ i from le_rfl)))
  exact fun le ↦ ⟨fun _ _ ↦ rfl,fun _ yes ↦ decide_eq_true ((of_decide_eq_true yes).trans le)⟩

theorem target_row (sub : Sub (required hh i t).leaves M) : M.row i = true :=
  sub.2 i (TracePlan.mem_chosen.mp (mem_toRight.mp (LeafChoice.self_row hh i t)))

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem price_mono {N : Mask m q} (full : Cuts.Full hh k i t) (sub : Sub M N) :
    price M hh k i t ≤ price N hh k i t := by
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2
  obtain ⟨C,keep,deny⟩ := RunBook.build (roof_le run hit)
    (D := blocked N k t) (R := price N hh k i t)
    (fun b ↦ (free b).mono_right inter_subset_left) le_rfl
  exact lower (C := C) ⟨keep,fun b r mem ↦
    deny b r (inter_subset_inter_left (demand_mono sub) mem)⟩

theorem prefix_iff (R : Nat) :
    (∃ j : Slot q, ∃ C : Word m q R, Covers (result (through m j) C t) hh k i t) ↔
      Cuts.Full hh k i t ∧ price (through m i) hh k i t ≤ R := by
  constructor
  · rintro ⟨j,ok⟩
    obtain ⟨sub,full,low⟩ := (exact_price run hit R).mp ok
    have le : i ≤ j := of_decide_eq_true (target_row sub)
    exact ⟨full,(price_mono run hit full (through_le.mpr le)).trans low⟩
  exact fun ok ↦ ⟨i,(exact_price run hit R).mpr ⟨through_needed run hit.2.2,ok⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
