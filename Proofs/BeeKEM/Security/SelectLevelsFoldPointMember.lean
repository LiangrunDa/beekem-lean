module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamWire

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

open TracePlan (members roster LocalPeers InitialClear mem_chosen)
open Online.Adaptive.Ordinal (order_eq)
namespace Position

def number (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  if TracePlan.address i t b = .inl b then 0 else atSlot t i b

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem in_want (live : b ∈ members i t) : number i t b ∈ want hh i t b := by
  have mem : TracePlan.address i t b ∈ roster i t := mem_image_of_mem _ live
  have on := run.roster_required up mem
  cases row : TracePlan.address i t b with
  | inl a =>
    have eq := row_initial row
    subst a
    rw [row] at on
    exact mem_demand.mpr (.inl ⟨mem_chosen.mp on,by simp [number,row]⟩)
  | inr j =>
    rw [row] at on mem
    have rot := row_sent run up live row
    have last := (TracePlan.row_recent.mp (run.roster_recent up mem)).2 b rot
    refine mem_demand.mpr (.inr ⟨j,mem_chosen.mp on,rot,?_⟩)
    simp [number,row,order_eq run up rot last]

theorem want_iff (vis : LocalPeers i t) :
    r ∈ want hh i t b ↔ b ∈ members i t ∧ r = number i t b := by
  refine ⟨?_,fun ⟨m,e⟩ ↦ e.symm ▸ in_want run up m⟩
  intro h
  have eq := run.local_roster up vis
  rcases mem_demand.mp h with ⟨on,rfl⟩ | ⟨j,on,rot,rfl⟩
  · have mem : Sum.inl b ∈ roster i t := eq ▸ mem_chosen.mpr on
    obtain ⟨a,live,row⟩ := mem_image.mp mem
    have same := row_initial row
    subst a
    exact ⟨live,by simp [number,row]⟩
  have mem : Sum.inr j ∈ roster i t := eq ▸ mem_chosen.mpr on
  obtain ⟨a,live,row⟩ := mem_image.mp mem
  have same := run.log.toActual.unique _ (Nat.succ_pos _) _ _ (row_sent run up live row) rot
  subst a
  have last := (TracePlan.row_recent.mp (run.roster_recent up mem)).2 b rot
  exact ⟨live,by simp [number,row,order_eq run up rot last]⟩

theorem number_le (live : b ∈ members i t) : number i t b ≤ q+1 :=
  demand_le run (in_want run up live)

theorem number_zero (live : b ∈ members i t) :
    number i t b = 0 ↔ TracePlan.address i t b = .inl b := by
  cases row : TracePlan.address i t b with
  | inl a =>
    have eq := row_initial row
    subst a
    simp [number,row]
  | inr j =>
    have rot := row_sent run up live row
    have mem : Sum.inr j ∈ roster i t := mem_image.mpr ⟨b,live,row⟩
    have last := (TracePlan.row_recent.mp (run.roster_recent up mem)).2 b rot
    have pos : 0 < atSlot t i b := (order_eq run up rot last) ▸ Turns.pos_at rot
    simp [number,row,Nat.ne_of_gt pos]

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
