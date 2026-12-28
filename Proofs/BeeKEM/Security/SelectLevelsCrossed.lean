module

public import Proofs.BeeKEM.Security.SelectLevelsEdits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

open Neighborhood (radix expand size)

variable (s : Schedule m q) (R : Nat)

def centers : Menu m q (radix m q) where
  mask j a := center s a.val j
  active j a := center_active s a.val j
  fallback := ⟨0,Nat.succ_pos _⟩

def variations : Menu m q (radix m q * size m q R) :=
  expand (centers s) R

def Crossed (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Cut.Pairs s.place (excluded k i t) (necessary i t) (R+1)

theorem crossed_iff :
    Crossed s R k i t ↔
      ∀ a : Fin (radix m q), R < Cut.cost s.place (excluded k i t) (necessary i t) a.val := by
  rw [Crossed,Cut.pairs_iff s.bound]
  exact ⟨fun h a ↦ h a.val (Nat.le_of_lt_succ a.isLt),
    fun h u le ↦ h ⟨u,Nat.lt_succ_of_le le⟩⟩

theorem variations_iff :
    (variations s R).CoversWallet k i t ↔ ¬ Blocked k i t ∧ ¬ Crossed s R k i t := by
  have eq := Neighborhood.near_iff (centers s) R i
    (fun M ↦ M.Rostered t.dag t.log ∧ M.OutsideWallet t.log k)
  rw [crossed_iff]
  refine eq.symm.trans ?_
  constructor
  · rintro ⟨M,active,⟨a,small⟩,ok⟩
    obtain ⟨free,le⟩ := (close_iff (k := k) (t := t) (i := i) s a.val R).mp ⟨M,active,small,ok⟩
    exact ⟨free,fun h ↦ le.not_gt (h a)⟩
  rintro ⟨free,notAll⟩
  obtain ⟨a,le⟩ := not_forall.mp notAll
  obtain ⟨M,active,small,ok⟩ := (close_iff (k := k) (i := i) s a.val R).mpr ⟨free,not_lt.mp le⟩
  exact ⟨M,active,⟨a,small⟩,ok⟩

theorem variations_cleared :
    Cleared (variations s R) k i t ↔ (variations s R).CoversWallet k i t := by
  refine ⟨?_,Or.inl⟩
  rintro (ok|all)
  · exact ok
  have ready := greatest_iff (Profile.entire_rostered (q := q) t) |>.mp all
  have empty : excluded k i t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a mem
    have yes : value (Profile.entire m q) a = true := by cases a <;> rfl
    exact Bool.false_ne_true ((mem_excluded.mp mem).2.symm.trans (ready.atCoord a yes))
  rw [variations_iff]
  refine ⟨fun h ↦ blocked_iff.mp h (all.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)),?_⟩
  intro bad
  obtain ⟨E,card,_,_,ok⟩ := bad
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < E.card by rw [card]; exact Nat.succ_pos R)
  exact Finset.notMem_empty _ (empty ▸ (ok x hx).1)

theorem variations_rejected :
    rejected (variations s R) k i t ↔
      Screen.Accept k i.val t ∧ (Blocked k i t ∨ Crossed s R k i t) := by
  rw [rejected,variations_cleared,variations_iff,not_and_or,not_not,not_not]

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
