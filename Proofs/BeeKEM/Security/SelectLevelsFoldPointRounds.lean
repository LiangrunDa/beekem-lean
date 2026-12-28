module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointOpen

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

variable {d : Nat}

def aligned (tag : User m → Fin d) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b ∈ members i t, 0 < atSlot t i b ∧
    ∀ c, tag b = tag c →
      (c ∈ members i t ∨ ∃ j ≤ i, Query.update c (j.val+1) ∈ t.log ∧
        atSlot t j c = atSlot t i b) → atSlot t i c = atSlot t i b

def rounds (tag : User m → Fin d) (i : Slot q) (t : Transcript (User m)) :=
  TracePlan.Regular i t ∧ aligned tag i t

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem regular_number (reg : TracePlan.Regular i t) (live : b ∈ members i t) :
    number i t b = atSlot t i b := by
  unfold number
  split
  · rename_i row
    have mem : Sum.inl b ∈ roster i t := mem_image.mpr ⟨b,live,row⟩
    have need := mem_chosen.mp (run.roster_required hit.2.2 mem)
    have recent := (TracePlan.stale_empty hit.2.2).mp (run.no_stale hit reg) (.inl b) need
    apply le_antisymm (Nat.zero_le _)
    apply le_of_not_gt
    intro pos
    obtain ⟨o,here,rot⟩ := Timing.counter_pos.mp pos
    exact TracePlan.initial_recent.mp recent o here rot
  rfl

theorem of_rounds {tag : User m → Fin d} (ok : rounds tag i t) :
    LocalPeers i t ∧ InitialClear k i t ∧ sync tag (plain m q) i t ∧
      spare tag (plain m q) k i t := by
  obtain ⟨reg,same⟩ := ok
  have num := fun b live ↦ regular_number run hit reg live (b := b)
  have pos (b) (live : b ∈ members i t) : 0 < number i t b := by
    rw [num b live]
    exact (same b live).1
  refine ⟨(run.sees_ordered hit.2.2 reg.2).localPeers,
    (clear_iff run hit).mpr ?_,(plain_iff run hit tag).mpr ?_,?_⟩
  · exact fun b m h ↦ ((pos b m).ne' h).elim
  · intro b m c n eq
    rw [num b m,num c n]
    exact ((same b m).2 c eq (.inl n)).symm
  intro b m c _ eq
  apply open_member run hit m (pos b m) (c := c)
  rw [num b m]
  exact fun j le rot now ↦ (same b m).2 c eq (.inr ⟨j,le,rot,now⟩)

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
