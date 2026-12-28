module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockReasons

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot checkpoint)

def short (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ ¬ Clear k (i.val+1) t.log

theorem mask_eq (i : Slot q) :
    (Wallet.prefixMenu m q).mask i 0 = (Profile.through m 1 i).leaves := by
  have eq : (fun j : Slot q ↦ decide (j ≤ i)) =
      (fun j : Slot q ↦ decide (0 < (if j ≤ i then 1 else 0 : Nat))) := by
    funext j
    by_cases le : j ≤ i <;> simp [le]
  exact congrArg (Mask.mk (fun _ : User m ↦ true)) eq

theorem rejected (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Wallet.rejected (Wallet.prefixMenu m q) k i t ↔ short k i t := by
  rw [Wallet.rejected,Wallet.cleared_prefix,mask_eq,through_iff (by decide : 0 < 1),short]

theorem short_iff :
    short k i t ↔ Screen.Accept k i.val t ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧ later t.log s x (cut t i x s) < k := by
  simp only [short,Clear,not_forall,not_le,exists_prop,cut]

theorem short_reasons (log : EntryLog t.dag t.log) (pos : 0 < k) :
    short k i t ↔ Screen.Accept k i.val t ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧ (Early i t x s ∨ Excess k i t x s) :=
  and_congr_right fun hit ↦ reasons log hit pos

theorem short_of_early (log : EntryLog t.dag t.log) (pos : 0 < k)
    (hit : Screen.Accept k i.val t) (leak : Query.compromise x s ∈ t.log)
    (yes : Early i t x s) : short k i t :=
  (short_reasons log pos).mpr ⟨hit,x,s,leak,.inl yes⟩

theorem Stable.not_short (log : EntryLog t.dag t.log) (yes : Stable i t) : ¬ short k i t :=
  fun bad ↦ bad.2 (Stable.clear log bad.1 yes)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
