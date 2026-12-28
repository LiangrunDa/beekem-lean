module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamRow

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

open TracePlan (members people roster chosen mem_chosen LocalPeers)

def active (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  (want hh i t b).Nonempty

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem member_active (live : b ∈ members i t) : active hh i t b := by
  have mem : TracePlan.address i t b ∈ roster i t := mem_image_of_mem _ live
  have needed := run.roster_required up mem
  cases row : TracePlan.address i t b with
  | inl a =>
    have eq := row_initial row
    subst a
    rw [row] at needed
    exact ⟨0,mem_demand.mpr (.inl ⟨mem_chosen.mp needed,rfl⟩)⟩
  | inr j =>
    rw [row] at needed
    exact ⟨_,mem_demand.mpr (.inr ⟨j,mem_chosen.mp needed,row_sent run up live row,rfl⟩)⟩

theorem active_people (yes : active hh i t b) : b ∈ people i t := by
  obtain ⟨_,mem⟩ := yes
  exact need_people run up mem

theorem active_iff (peer : LocalPeers i t) : active hh i t b ↔ b ∈ members i t := by
  refine ⟨?_,member_active run up⟩
  rintro ⟨u,hu⟩
  have roster_eq := run.local_roster up peer
  rcases mem_demand.mp hu with ⟨on,_⟩|⟨j,on,sent,_⟩
  · have mem : Sum.inl b ∈ roster i t := roster_eq ▸ mem_chosen.mpr on
    obtain ⟨a,live,row⟩ := mem_image.mp mem
    exact row_initial row ▸ live
  have mem : Sum.inr j ∈ roster i t := roster_eq ▸ mem_chosen.mpr on
  obtain ⟨a,live,row⟩ := mem_image.mp mem
  have eq := run.log.toActual.unique _ (Nat.succ_pos _) _ _ (row_sent run up live row) sent
  exact eq ▸ live

omit up in
theorem exists_positive (yes : active hh i t b) :
    ∃ u, request hh k i t (b,u) true := by
  obtain ⟨r,mem⟩ := yes
  exact ⟨⟨r,Nat.lt_succ_of_le (demand_le run mem)⟩,mem⟩

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
