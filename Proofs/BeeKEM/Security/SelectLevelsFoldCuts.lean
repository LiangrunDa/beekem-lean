module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAll
public import Proofs.BeeKEM.Security.SelectLevelsReentryPrice
public import Proofs.BeeKEM.Security.SelectLevelsFilterBook
public import Proofs.BeeKEM.Security.SelectLevelsSharedJoin
public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsCount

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

def mask (i : Slot q) (A : Finset (User m)) (J : Finset (Slot q)) : Mask m q where
  initial b := decide (b ∈ A)
  row j := decide (j = i ∨ j < i ∧ j ∈ J)

def initial (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (chosen (required hh i t)).toLeft

def old (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (chosen (required hh i t)).toRight.erase i

def held (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (fee k i t).toRight

theorem row_off {j : Slot q} (lt : j < i) :
    j ∈ held k i t ↔ Labeling.permitted k t (.inr j) = false := by
  rw [held,fee,mem_toRight,mem_inter,Exposure.revealed_iff,and_iff_right_of_imp]
  intro no
  rw [← Bool.not_eq_true,Labeling.permitted_row] at no
  push Not at no
  obtain ⟨_,_,_,_,up,_⟩ := no
  exact Cover.of_update lt up

theorem free_iff :
    (mask i A J).OutsideWallet t.log k ↔
      Disjoint A (blocked k t) ∧ Labeling.permitted k t (.inr i) = true ∧ Disjoint J (held k i t) := by
  rw [Labeling.wallet_iff_permitted]
  constructor
  · intro ok
    refine ⟨disjoint_left.mpr (fun b mem bad ↦ ?_),ok (.inr i) (decide_eq_true (.inl rfl)),
      disjoint_left.mpr (fun j mem bad ↦ ?_)⟩
    · have eq := ok (.inl b) (decide_eq_true mem)
      exact Bool.noConfusion (eq.symm.trans ((LeafChoice.mem_blocked (h := 0) (q := q)).mp bad))
    have lt : j < i := Replay.Nearby.before (mem_inter.mp (mem_toRight.mp bad)).1
    have eq := ok (.inr j) (decide_eq_true (.inr ⟨lt,mem⟩))
    exact Bool.noConfusion (eq.symm.trans ((row_off lt).mp bad))
  rintro ⟨left,own,right⟩ (b|j) on
  · rw [← Bool.not_eq_false]
    exact fun no ↦ disjoint_left.mp left (of_decide_eq_true on)
      ((LeafChoice.mem_blocked (h := 0) (q := q)).mpr no)
  rcases (of_decide_eq_true on : j = i ∨ j < i ∧ j ∈ J) with rfl|⟨lt,mem⟩
  · exact own
  rw [← Bool.not_eq_false]
  exact fun no ↦ disjoint_left.mp right mem ((row_off lt).mpr no)

theorem contains_iff (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    Neighborhood.Sub (required hh i t).leaves (mask i A J) ↔
      initial hh i t ⊆ A ∧ old hh i t ⊆ J := by
  constructor
  · rintro ⟨left,right⟩
    refine ⟨fun b mem ↦ of_decide_eq_true (left b (mem_chosen.mp (mem_toLeft.mp mem))),?_⟩
    intro j mem
    obtain ⟨ne,on⟩ := mem_erase.mp mem
    have yes : j = i ∨ j < i ∧ j ∈ J :=
      of_decide_eq_true (right j (mem_chosen.mp (mem_toRight.mp on)))
    exact (yes.resolve_left ne).2
  rintro ⟨left,right⟩
  refine ⟨fun b on ↦ decide_eq_true (left (mem_toLeft.mpr (mem_chosen.mpr on))),?_⟩
  intro j on
  apply decide_eq_true
  by_cases eq : j = i
  · exact .inl eq
  have early : j < i := Replay.Nearby.before (run.active_touched up
    (Replay.Nearby.mem_active.mpr ⟨fun same ↦ eq (Sum.inr.inj same),on⟩))
  exact .inr ⟨early,right (mem_erase.mpr ⟨eq,mem_toRight.mpr (mem_chosen.mpr on)⟩)⟩

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
