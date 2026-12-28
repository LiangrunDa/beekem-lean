module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointFamily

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

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem current (rot : Query.update b (j.val+1) ∈ t.log)
    (eq : atSlot t j b = atSlot t i b) :
    atSlot t j b ∉ bans k t b := by
  intro bad
  obtain ⟨s,leak,mem⟩ := mem_bans.mp bad
  obtain ⟨seen,small⟩ := (Turns.at_segment run.log leak rot).mp mem
  have count := Turns.split_at run.log leak rot seen
  have lt := lt_of_le_of_lt Scan.later_le small
  have gap : Timing.Gap k (atSlot t i b) (counter t.log s b) :=
    (Turns.checkpoint hit).gap run.log hit.1.1 leak ⟨_,seen,b,rot⟩
  unfold Timing.Gap at gap
  omega

theorem opens {v : Fin (q+2)} (pos : 0 < v.val)
    (localCount : ∀ j ≤ i, Query.update b (j.val+1) ∈ t.log →
      atSlot t j b = v.val → atSlot t i b = v.val) :
    avoids k i t b (some v) := by
  rintro a same bad
  cases same
  obtain ⟨off,demanded⟩ := mem_inter.mp bad
  rcases mem_demand.mp demanded with ⟨_,eq⟩|⟨j,before,rot,eq⟩
  · exact pos.ne' eq
  have yes := localCount j (of_decide_eq_true before) rot eq.symm
  exact current run hit rot (eq.symm.trans yes.symm) (eq ▸ off)

theorem open_member {c : User m} (live : b ∈ members i t) (pos : 0 < number i t b)
    (localCount : ∀ j ≤ i, Query.update c (j.val+1) ∈ t.log →
      atSlot t j c = number i t b → atSlot t i c = number i t b) :
    avoids k i t c (some (chosen i t b)) := by
  apply opens run hit
  · rwa [chosen_val run hit live]
  rwa [chosen_val run hit live]

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
