module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

def Small (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (r L : Nat) :=
  edits hh k i t ≤ r ∨ amount hh k i t ≤ Nat.log 2 L

def Active (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (r L : Nat) :=
  InitialClear k i t ∧ ExtraClear hh k i t ∧ Small hh k i t r L

def changes (X : Finset (Coord m q)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min X.toLeft.card (blocked k t).card + min (X.toRight.erase i).card (held k i t).card

def Current (k : Nat) (i : Slot q) (t : Transcript (User m)) (r L : Nat) :=
  Ordered i t ∧ InitialClear k i t ∧
    (changes (roster i t) k i t ≤ r ∨ units (roster i t) k i t ≤ Nat.log 2 L)

theorem current_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (order : Ordered i t) : Active hh k i t r L ↔ Current k i t r L := by
  have no := TracePlan.extra_clear_empty (run.ordered_extra hit.2.2 order) (k := k)
  have eq : edits hh k i t = changes (roster i t) k i t := by
    rw [edits,initial,old,run.ordered_roster hit.2.2 order]
    rfl
  rw [Current,Active,Small,and_iff_right order,and_iff_right no,eq,ordered_amount run hit order]

theorem current_active (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Current k i t r L) : Active hh k i t r L :=
  (current_iff run hit ok.1).mpr ok

theorem active_price (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < L) (ok : Active hh k i t r L) :
    Full hh k i t ∧ price hh k i t ≤ (q+1)^r + L^4 := by
  have full : Full hh k i t := (run.full_roster hit).mpr ⟨ok.1,ok.2.1⟩
  refine ⟨full,?_⟩
  rcases ok.2.2 with few|few
  · exact (edits_bound run hit full).trans ((Nat.pow_le_pow_right
      (Nat.succ_pos _) few).trans (Nat.le_add_right _ _))
  exact (log_upper pos few).trans (Nat.le_add_left _ _)

theorem small_of_total (small : total hh k i t ≤ Nat.log 2 L) :
    Small hh k i t r L := by
  right
  have le := log_lower (price_total (hh := hh) (k := k) (i := i) (t := t))
  rw [Nat.log_pow (by decide : 1 < 2)] at le
  exact le.trans small

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
