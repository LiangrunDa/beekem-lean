module

public import Proofs.BeeKEM.Security.SelectLevelsHeightMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (radix)

variable {i : Slot q} {t : Transcript (User m)} {k r : Nat}

def multiplicity (k : Nat) (i : Slot q) (t : Transcript (User m)) : Nat :=
  (Finset.univ : Finset (Fin (radix m q))).inf' ⟨⟨0,Nat.succ_pos _⟩,Finset.mem_univ _⟩ fun a ↦
    Cut.cost (serial m q).place (excluded k i t) (necessary i t) a.val

theorem crossed_iff_lt :
    Crossed (serial m q) r k i t ↔ r < multiplicity k i t := by
  erw [crossed_iff,multiplicity,Finset.lt_inf'_iff]
  simp only [Finset.mem_univ,true_implies]

theorem pairs_iff_le :
    Cut.Pairs (serial m q).place (excluded k i t) (necessary i t) r ↔
      r ≤ multiplicity k i t := by
  cases r with
  | zero => exact iff_of_true ⟨∅,rfl,by simp,by simp,by simp⟩ (Nat.zero_le _)
  | succ r => exact crossed_iff_lt

theorem bound_on_pairs (hit : Screen.Accept k i.val t) (free : ¬ Blocked k i t)
    {v : BeeKEM.Sample (User m) P} (log : Roster.Aligned v t.dag t.log)
    (pos : 0 < multiplicity k i t) :
    2 * multiplicity k i t + 2 ≤ t.log.length ∧
    multiplicity k i t ≤ (t.dag.past (i.val+1)).card + 1 ∧ multiplicity k i t ≤ i.val+1 := by
  have pair := crossed_iff_lt.mpr (show multiplicity k i t - 1 < multiplicity k i t by omega)
  obtain ⟨len,past,idx⟩ := pending_bounds _ k i log ⟨hit,.inr pair⟩ free
  omega

def tailEvent (r k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Blocked k i t ∨ r ≤ multiplicity k i t)

def layer (r k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ Blocked k i t ∧ multiplicity k i t = r

theorem tail_zero : tailEvent 0 k i t ↔ Screen.Accept k i.val t := by
  simp only [tailEvent,Nat.zero_le,or_true,and_true]

theorem tail_succ : tailEvent (r+1) k i t ↔ pending r k i t := by
  rw [tailEvent,pending,crossed_iff_lt,Nat.succ_le_iff]

theorem tail_mono {a b : Nat} (le : a ≤ b) (hit : tailEvent b k i t) : tailEvent a k i t :=
  ⟨hit.1,hit.2.imp_right le.trans⟩

theorem layer_iff : layer r k i t ↔ tailEvent r k i t ∧ ¬ tailEvent (r+1) k i t := by
  constructor
  · rintro ⟨hit,free,eq⟩
    exact ⟨⟨hit,.inr eq.ge⟩,fun no ↦ eq.not_gt (no.2.resolve_left free)⟩
  rintro ⟨hit,no⟩
  have free : ¬ Blocked k i t := fun bad ↦ no ⟨hit.1,.inl bad⟩
  exact ⟨hit.1,free,le_antisymm (Nat.le_of_not_gt fun lt ↦ no ⟨hit.1,.inr lt⟩)
    (hit.2.resolve_left free)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Wallet
