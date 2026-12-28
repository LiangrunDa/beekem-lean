module

public import Proofs.BeeKEM.Security.RetryCount
public import Proofs.BeeKEM.Security.ResidualRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

open Finset

variable (C : Menu m q w) (k : Nat) (t : Transcript (User m))

def check (i : Slot q) (j : Fin w) : Bool := Scan.walletRule k i (C.mask i j) t.dag t.log

def Rich (a : Nat) : Prop :=
  ∀ i : Slot q, Screen.Accept k i.val t → Dense a (check C k t i)

def screen : Bool :=
  (List.finRange (q+1)).all fun j ↦ !Screen.judge k j.val t ||
    Scan.walletRule k j (C.mask j ((C.byWallet k).part j t)) t.dag t.log

theorem screen_iff :
    screen C k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t → C.CoversWallet k i t := by
  simp only [screen, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
    Bool.not_eq_true', ← Menu.coversWallet_iff, ← Screen.judge_iff]
  apply forall_congr'
  intro j
  cases Screen.judge k j.val t <;> simp

theorem clears (hit : screen C k t = true) : clear q k t = true := by
  refine (clear_iff t).mpr fun i sc ↦ ?_
  exact Scan.outsideWallet_iff.mp (C.clear_of_wallet ((screen_iff ..).mp hit i sc))

variable (length : 0 < L) (s : Fin (w^L))

def table : Menu m q L where
  mask i j := C.mask i (finFunctionFinEquiv.symm s j)
  active _ _ := C.active _ _
  fallback := ⟨0,length⟩

theorem failed_iff (p : Fin w → Bool) (n : Fin (w^L)) :
    n ∈ failed p L ↔ ∀ j, p (finFunctionFinEquiv.symm n j) = false :=
  ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem miss_iff :
    screen (table C length s) k t = false ↔
      ∃ i : Slot q, Screen.Accept k i.val t ∧ s ∈ failed (check C k t i) L := by
  rw [Bool.eq_false_iff, Ne, screen_iff]
  push Not
  simp only [failed_iff, Bool.eq_false_iff, Ne, check,
    Scan.walletRule_iff, Menu.CoversWallet, table, not_exists]

def uncovered : Finset (Fin (w^L)) :=
  univ.filter fun s ↦ screen (table C length s) k t = false

theorem missing (pos : 0 < a) (rep : 0 < r) (rich : Rich C k t a) :
    2^r * (uncovered C k t (Nat.mul_pos pos rep)).card ≤ (q+1) * w^(a*r) := by
  classical
  let slots := univ.filter fun i : Slot q ↦ Screen.Accept k i.val t
  let bad := fun i ↦ failed (check C k t i) (a*r)
  have exactSet : uncovered C k t (Nat.mul_pos pos rep) = slots.biUnion bad := by
    ext n
    simp [uncovered, miss_iff, slots, bad]
  rw [exactSet]
  have size : slots.card ≤ q+1 := by simpa [Slot] using card_le_univ slots
  calc
    _ ≤ 2^r * ∑ i ∈ slots, (bad i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _i ∈ slots, w^(a*r) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi ↦ count pos (rich i (mem_filter.mp hi).2) r
    _ = slots.card * w^(a*r) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
