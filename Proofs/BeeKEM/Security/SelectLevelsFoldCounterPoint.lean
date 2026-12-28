module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelWire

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

abbrev Addr (m q : Nat) := User m × Fin (q+2)

variable {f : Addr m q → Bool}

def deny (f : Addr m q → Bool) (b : User m) (u : Nat) := f (b,index q u) = false

noncomputable def policy (i : Slot q) (f : Addr m q → Bool) :=
  restrictPolicy (constant (through m i)) (chart q (deny f)).policy

theorem demand_le (run : Replay.RealLog q hh k t) (mem : r ∈ demand M t b) :
    r ≤ q+1 := by
  rcases mem_demand.mp mem with ⟨_,rfl⟩ | ⟨j,_,up,rfl⟩
  · exact Nat.zero_le _
  exact issued_le run up

def request (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (a : Addr m q) (bit : Bool) :=
  if bit then a.2.val ∈ want hh i t a.1 else a.2.val ∈ blocked (through m i) k t a.1

theorem fit_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers ((policy i f).atLog t) hh k i t ↔
      ∀ a bit, request hh k i t a bit → f a = bit := by
  change Covers (restrictMask (through m i) ((chart q (deny f)).policy.atLog t)) hh k i t ↔ _
  rw [Covers,outside run,subset_iff,RunBook.sub_iff run hit,
    and_iff_right (through_needed run hit.2.2)]
  constructor
  · rintro ⟨off,on⟩ ⟨b,v⟩ (_|_) need
    · have h := off b v.val need
      simpa only [deny,show index q v.val = v from Fin.ext (index_eq (Nat.le_of_lt_succ v.isLt))]
        using h
    have h := on b v.val need
    simpa only [deny,show index q v.val = v from Fin.ext (index_eq (Nat.le_of_lt_succ v.isLt)),
      Bool.not_eq_false] using h
  intro ok
  constructor
  · intro b r mem
    apply ok (b,index q r) false
    change (index q r).val ∈ blocked (through m i) k t b
    rwa [index_eq (demand_le run (mem_inter.mp mem).2)]
  intro b r mem
  rw [deny,Bool.not_eq_false]
  apply ok (b,index q r) true
  change (index q r).val ∈ want hh i t b
  rwa [index_eq (demand_le run mem)]

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
