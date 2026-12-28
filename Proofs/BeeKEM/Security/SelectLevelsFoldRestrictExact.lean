module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictBase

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

noncomputable def result (M : Mask m q) (C : Word m q R) (t : Transcript (User m)) :=
  restrictMask M ((chart q (denies C)).policy.atLog t)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem covers_iff :
    Covers (result M C t) hh k i t ↔ Neighborhood.Sub (required hh i t).leaves M ∧
      Separates C (want hh i t) (blocked M k t) := by
  rw [Covers,result,outside run,subset_iff,RunBook.sub_iff run hit,Separates]
  tauto

theorem exact_price (R : Nat) :
    (∃ C : Word m q R, Covers (result M C t) hh k i t) ↔
      Neighborhood.Sub (required hh i t).leaves M ∧
      Online.Cuts.Full hh k i t ∧ price M hh k i t ≤ R := by
  constructor
  · rintro ⟨C,yes⟩
    obtain ⟨sub,sep⟩ := (covers_iff run hit).mp yes
    exact ⟨sub,Online.Cuts.full_of_cover run hit yes,lower sep⟩
  rintro ⟨sub,full,fee⟩
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2
  obtain ⟨C,sep⟩ := RunBook.build (roof_le run hit)
    (D := blocked M k t) (fun b ↦ (free b).mono_right inter_subset_left) fee
  exact ⟨C,(covers_iff run hit).mpr ⟨sub,sep⟩⟩

theorem price_le (M : Mask m q) (full : Online.Cuts.Full hh k i t) :
    price M hh k i t ≤ RunBook.price hh k i t := by
  obtain ⟨C,yes⟩ := (RunBook.exact_price _ run hit).mpr ⟨full,le_rfl⟩
  obtain ⟨keep,deny⟩ := (RunBook.cover_iff run hit).mp yes
  apply lower (C := C)
  refine ⟨keep,fun b r mem ↦ deny b r ?_⟩
  obtain ⟨bad,take⟩ := mem_inter.mp mem
  exact mem_inter.mpr ⟨bad,present_of take⟩

theorem zero_iff :
    Covers M hh k i t ↔ Neighborhood.Sub (required hh i t).leaves M ∧
      Online.Cuts.Full hh k i t ∧ price M hh k i t = 0 := by
  have eq (C : Word m q 0) :
      Covers (result M C t) hh k i t ↔ Covers M hh k i t := by
    rw [covers_iff run hit,Separates,Covers,Turns.outside_iff run.log]
    have none : ∀ b r, ¬denies C b r := fun _ _ ⟨j,_⟩ ↦ Fin.elim0 j
    constructor
    · rintro ⟨sub,_,no⟩
      exact ⟨fun b ↦ disjoint_left.mpr fun r yes bad ↦
        none b r (no b r (mem_inter.mpr ⟨bad,yes⟩)),sub⟩
    rintro ⟨free,sub⟩
    exact ⟨sub,fun b r _ ↦ none b r,fun b r mem ↦
      (disjoint_left.mp (free b) (mem_inter.mp mem).2 (mem_inter.mp mem).1).elim⟩
  constructor
  · intro h
    obtain ⟨x,y,z⟩ := (exact_price run hit 0).mp ⟨Fin.elim0,(eq _).mpr h⟩
    exact ⟨x,y,Nat.eq_zero_of_le_zero z⟩
  rintro ⟨x,y,z⟩
  obtain ⟨C,yes⟩ := (exact_price run hit 0).mpr ⟨x,y,z.le⟩
  exact (eq C).mp yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
