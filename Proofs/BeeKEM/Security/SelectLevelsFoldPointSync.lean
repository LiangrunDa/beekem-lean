module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointTable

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

def plain (m q : Nat) : Names m q := fun _ ↦ Equiv.refl _

def uniform (tag : User m → Fin d) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b ∈ members i t, ∀ c ∈ members i t, tag b = tag c → number i t b = number i t c

def closed (tag : User m → Fin d) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b ∈ members i t, ∀ c, tag b = tag c → c ∈ members i t

theorem plain_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (tag : User m → Fin d) :
    sync tag (plain m q) i t ↔ uniform tag i t := by
  constructor
  · intro same b mb c mc eq
    have val : (chosen i t b).val = (chosen i t c).val :=
      congrArg Fin.val (same b mb c mc eq)
    rwa [chosen_val run hit mb,chosen_val run hit mc] at val
  intro same b mb c mc eq
  change index q (number i t b) = index q (number i t c)
  rw [same b mb c mc eq]

theorem closed_spare {tag : User m → Fin d} (all : closed tag i t) (ρ : Names m q) :
    spare tag ρ k i t :=
  fun b m c n eq ↦ (n (all b m c eq)).elim

theorem spare_of_clock (run : Replay.RealLog q hh k t) {tag : User m → Fin d}
    (ρ : Names m q)
    (clock : ∀ b ∈ members i t, ∀ c ∉ members i t, tag b = tag c →
      ∀ s, Query.compromise c s ∈ t.log →
        k ≤ Scan.later t.log s c (PrefixClock.cut t i c s)) :
    spare tag ρ k i t := by
  intro b m c n eq j _ bad
  obtain ⟨s,leak,lt⟩ := (late_iff run).mpr ⟨j.val,bad⟩
  exact lt.not_ge (clock b m c n eq s leak)

theorem closed_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) {tag : User m → Fin d} (all : closed tag i t) :
    (∃ v, Covers ((policy i (read (table tag (plain m q) v))).atLog t) hh k i t) ↔
      InitialClear k i t ∧ uniform tag i t := by
  rw [table_iff run hit vis,and_iff_left (closed_spare all _),plain_iff run hit]

theorem clear_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    InitialClear k i t ↔
      ∀ b ∈ members i t, number i t b = 0 → ∀ s, Query.compromise b s ∈ t.log →
        k ≤ Scan.later t.log s b (Scan.lastAdd t.log s b) := by
  rw [TracePlan.initial_clear_iff]
  constructor
  · intro ok b m zero
    exact ok b (mem_image.mpr ⟨b,m,(number_zero run hit.2.2 m).mp zero⟩)
  intro ok b mem
  obtain ⟨a,live,row⟩ := mem_image.mp mem
  have eq := row_initial row
  subst a
  exact ok b live ((number_zero run hit.2.2 live).mpr row)

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
