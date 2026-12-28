module

public import Proofs.BeeKEM.Security.SelectLevelsTraceCosts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {k k' : Nat} {t : Transcript (User m)}

open Replay.Ranked (origin pending)

variable {i : Slot q} {hh : 0 < h} {R U r : Nat}

def upper (t : Transcript (User m)) := cutoff (Scan.capacities t.dag t.log)

theorem accepted_le (yes : Screen.Accept k i.val t) : (k : WithTop Nat) ≤ upper t :=
  le_cutoff.mpr fun _ mem ↦ Scan.capacity_bound yes.1.1 mem

theorem accept_iff (log : Timing.EntryLog t.dag t.log) (yes : Screen.Accept k i.val t)
    (pos : 0 < k') : Screen.Accept k' i.val t ↔ (k' : WithTop Nat) ≤ upper t := by
  refine ⟨accepted_le,fun le ↦ ⟨⟨?_,yes.1.2⟩,yes.2⟩⟩
  exact log.resize yes.1.1 pos fun _ _ _ _ pair ↦ le_cutoff.mp le _
    (Scan.mem_capacities.mpr ⟨_,_,_,_,pair,rfl⟩)

def Above (i : Slot q) (k : Nat) (t : Transcript (User m)) (a : WithTop Nat) :=
  Screen.Accept k i.val t ∧ a < (k : WithTop Nat)

theorem in_range (log : Timing.EntryLog t.dag t.log) (yes : Screen.Accept k i.val t)
    {a : WithTop Nat} (pos : 0 < k') :
    Above i k' t a ↔ a < (k' : WithTop Nat) ∧ (k' : WithTop Nat) ≤ upper t := by
  rw [Above,accept_iff log yes pos,and_comm]

theorem first (log : Timing.EntryLog t.dag t.log) (yes : Screen.Accept k i.val t)
    (lt : (r : WithTop Nat) < upper t) :
    Above i (r+1) t r ∧ ∀ b, Above i b t r → r+1 ≤ b := by
  refine ⟨(in_range log yes (Nat.succ_pos r)).mpr ⟨WithTop.coe_lt_coe.mpr
    (Nat.lt_succ_self r),?_⟩,fun b hit ↦ WithTop.coe_lt_coe.mp hit.2⟩
  cases eq : upper t with
  | top => exact le_top
  | coe b =>
    rw [eq] at lt
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp lt))

theorem threshold_bound (eq : threshold hh R U i t = (r : WithTop Nat)) :
    r ≤ t.log.length := by
  rw [threshold] at eq
  split at eq
  · exact (expiry_witness (F := (required hh i t).leaves) (t := t) eq).1
  exact (expiry_witness eq).1

theorem interval (hh : 0 < h) (log : Timing.EntryLog t.dag t.log)
    (yes : Screen.Accept k i.val t) (pos : 0 < k') :
    pending (origin m q h) k' R U i t ↔
      threshold hh R U i t < (k' : WithTop Nat) ∧ (k' : WithTop Nat) ≤ upper t :=
  (pending_iff hh).trans (in_range log yes pos)

theorem nonempty (hh : 0 < h) (log : Timing.EntryLog t.dag t.log)
    (yes : Screen.Accept k i.val t) :
    (∃ b, 0 < b ∧ b ≤ t.log.length+1 ∧ pending (origin m q h) b R U i t) ↔
      threshold hh R U i t < upper t := by
  constructor
  · rintro ⟨b,pos,_,hit⟩
    have ok := (interval hh log yes pos).mp hit
    exact ok.1.trans_le ok.2
  intro lt
  cases eq : threshold hh R U i t with
  | top => rw [eq] at lt; exact (not_top_lt lt).elim
  | coe r =>
    rw [eq] at lt
    refine ⟨r+1,Nat.succ_pos _,Nat.succ_le_succ (threshold_bound eq),?_⟩
    rw [pending_iff hh,eq]
    exact (first log yes lt).1

theorem all_covered (hh : 0 < h) (log : Timing.EntryLog t.dag t.log)
    (yes : Screen.Accept k i.val t) :
    (∀ b, ¬ pending (origin m q h) b R U i t) ↔ upper t ≤ threshold hh R U i t := by
  constructor
  · intro all
    by_contra! lt
    obtain ⟨b,_,_,bad⟩ := (nonempty hh log yes).mpr lt
    exact all b bad
  intro le b bad
  obtain ⟨hit,lt⟩ := (pending_iff hh).mp bad
  exact lt.not_ge ((accepted_le hit).trans le)
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
