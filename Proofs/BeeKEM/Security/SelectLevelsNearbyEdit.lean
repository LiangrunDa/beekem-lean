module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyColors

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

def different (c : Seed m q h) (M : Profile m q) : Coord m q → Bool
  | .inl u => decide (c.1 u ≠ M.initial u)
  | .inr j => decide ((c.2 j).val ≠ M.keep j)

def edits (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) (M : Profile m q) :=
  Biased.used i t (different c M)

def change (c : Seed m q h) (v : Coord m q → Bool) (y : Colors q h) : Seed m q h :=
  (fun u ↦ if v (.inl u) then !(c.1 u) else c.1 u,
   fun j ↦ if v (.inr j) then (c.2 j).succAbove (y j) else c.2 j)

variable {d R L W : Nat} {i j : Slot q} {M : Profile m q}
    {t : Transcript (User m)} {c : Seed m q h}

theorem before (mem : Sum.inr j ∈ touched i t.log) : j < i := by
  obtain ⟨p,_,eq⟩ := (Cover.mem_touched ..).mp mem
  cases p with
  | create x op => cases op <;> simp [Cover.entry] at eq
  | add => rw [Cover.entry] at eq; split at eq <;> simp at eq
  | update x op =>
    rw [Cover.entry] at eq
    split at eq
    next ok =>
      obtain rfl := Sum.inr.inj (Option.some.inj eq)
      change (Repeated.slot q op).val < i.val
      rw [Repeated.slot_val (by omega)]
      omega
    contradiction
  | _ => simp [Cover.entry] at eq

theorem edits_eq {r : Seed m q h} (agree : Agrees (touched i t.log) M r) :
    edits i t c (encode i r) = edits i t c M := by
  apply filter_congr
  rintro (u | j) mem
  · simp only [different,encode,agree.1 u (mem_toLeft.mpr mem)]
  simp only [different,agree.keep (before mem) mem]

theorem alt (hh : 0 < h) (cap : ∀ j, M.keep j ≤ h) (c : Seed m q h) :
    ∃ y : Colors q h, ∀ j, (c.2 j).val ≠ M.keep j →
      ((c.2 j).succAbove (y j)).val = M.keep j := by
  have step (j : Slot q) : ∃ b : Fin h, (c.2 j).val ≠ M.keep j →
      ((c.2 j).succAbove b).val = M.keep j := by
    by_cases eq : (c.2 j).val = M.keep j
    · exact ⟨⟨0,hh⟩,fun ne ↦ (ne eq).elim⟩
    have ne : (⟨M.keep j,Nat.lt_succ_of_le (cap j)⟩ : Fin (h+1)) ≠ c.2 j :=
      fun e ↦ eq (congrArg Fin.val e.symm)
    obtain ⟨b,ok⟩ := Fin.exists_succAbove_eq ne
    exact ⟨b,fun _ ↦ congrArg Fin.val ok⟩
  exact Classical.skolem.mp step

variable {T : CoveringArray.Table (Coord m q) L} {Y : Fin W → Colors q h}

theorem reach (hh : 0 < h) (mask : Biased.Covers d R T) (paint : Covers R Y)
    (cap : ∀ j, M.keep j ≤ h) (small : (touched i t.log).card ≤ d*R)
    (close : (edits i t c M).card ≤ R) :
    ∃ a b, Agrees (touched i t.log) M (change c (T a) (Y b)) := by
  obtain ⟨a,agree,_⟩ := mask.pattern (touched i t.log) (different c M) close small
  obtain ⟨y,other⟩ := alt hh cap c
  obtain ⟨b,colors⟩ := paint (edits i t c M).toRight (card_toRight_le.trans close) y
  refine ⟨a,b,?_,?_⟩
  · intro u mem
    have eq := agree (.inl u) (mem_toLeft.mp mem)
    simp only [change,eq,different]
    cases c.1 u <;> cases M.initial u <;> decide
  intro j mem
  have eq := agree (.inr j) (mem_toRight.mp mem)
  simp only [change,eq,different,decide_eq_true_eq]
  split
  next ne =>
    have used : j ∈ (edits i t c M).toRight :=
      mem_toRight.mpr (mem_filter.mpr ⟨mem_toRight.mp mem,decide_eq_true ne⟩)
    rw [colors j used]
    exact other j ne
  exact not_not.mp (by assumption)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
