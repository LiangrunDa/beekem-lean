module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointMember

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

abbrev Code (q : Nat) := Option (Fin (q+2))

def chosen (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  index q (number i t b)

def read (f : User m → Code q) (a : Addr m q) :=
  decide (f a.1 = some a.2)

def avoids (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) (v : Code q) :=
  ∀ j, v = some j → j.val ∉ blocked (through m i) k t b

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem chosen_val (live : b ∈ members i t) :
    (chosen i t b).val = number i t b :=
  index_eq (number_le run hit.2.2 live)

theorem chosen_avoids (vis : LocalPeers i t) (clear : InitialClear k i t)
    (live : b ∈ members i t) :
    avoids k i t b (some (chosen i t b)) := by
  have outside := ((TracePlan.full_iff hh).mp ((run.local_full hit vis).mpr clear)).2
  have safe := (Turns.outside_iff run.log).mp outside b
  rintro j h bad
  cases h
  rw [chosen_val run hit live] at bad
  exact disjoint_left.mp safe (in_want run hit.2.2 live) (mem_inter.mp bad).1

theorem read_iff (vis : LocalPeers i t) (f : User m → Code q) :
    Covers ((policy i (read f)).atLog t) hh k i t ↔
      InitialClear k i t ∧
      (∀ b ∈ members i t, f b = some (chosen i t b)) ∧
      (∀ b ∉ members i t, avoids k i t b (f b)) := by
  constructor
  · intro yes
    have fit := (fit_iff run hit).mp yes
    refine ⟨(run.local_full hit vis).mp (Online.Cuts.full_of_cover run hit yes),?_,?_⟩
    · intro b live
      apply of_decide_eq_true (fit (b,chosen i t b) true ?_)
      change (chosen i t b).val ∈ want hh i t b
      rw [chosen_val run hit live]
      exact in_want run hit.2.2 live
    intro b _ j eq bad
    have off := fit (b,j) false bad
    simp [read,eq] at off
  rintro ⟨clear,on,off⟩
  rw [fit_iff run hit]
  rintro ⟨b,j⟩ (_|_) h
  · apply decide_eq_false
    change f b ≠ some j
    intro yes
    by_cases live : b ∈ members i t
    · exact chosen_avoids run hit vis clear live j ((on b live).symm.trans yes) h
    exact off b live j yes h
  obtain ⟨live,eq⟩ := (want_iff run hit.2.2 vis (r := j.val) (b := b)).mp h
  have same : j = chosen i t b := Fin.ext (eq.trans (chosen_val run hit live).symm)
  exact decide_eq_true (same.symm ▸ on b live : f b = some j)

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
