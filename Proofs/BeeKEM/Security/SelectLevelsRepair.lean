module

public import Proofs.BeeKEM.Security.SelectLevelsGreatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

structure Schedule (m q : Nat) where
  place : Coord m q → Nat
  bound : ∀ a, place a < (m+1)+(q+1)
  initial : ∀ x j, place (.inl x) ≤ place (.inr j)
  prior : ∀ {a b}, a < b → place (.inr a) ≤ place (.inr b)

def serial (m q : Nat) : Schedule m q where
  place := Sum.elim Fin.val (fun j ↦ (m+1)+j.val)
  bound a := by
    cases a <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
  initial x j := (Nat.le_of_lt x.isLt).trans (Nat.le_add_right _ _)
  prior h := Nat.add_le_add_left (Nat.le_of_lt h) _

variable (s : Schedule m q) (u : Nat)

def before : Mask m q :=
  ⟨fun x ↦ decide (s.place (.inl x) < u),fun j ↦ decide (s.place (.inr j) < u)⟩

def center (i : Slot q) : Mask m q :=
  ⟨(before s u).initial, fun j ↦ if j = i then true else (before s u).row j⟩

theorem center_active (i : Slot q) : (center s u i).row i = true := by simp [center]

theorem center_value {a : Coord m q} (other : a ≠ .inr i) :
    value (center s u i) a = decide (s.place a < u) := by
  rcases a with x | j
  · rfl
  have ne : j ≠ i := fun eq ↦ other (congrArg Sum.inr eq)
  simp [value,center,before,ne]

theorem before_rostered (t : Transcript (User m)) : (before s u).Rostered t.dag t.log := by
  intro j marked
  have lt : s.place (.inr j) < u := of_decide_eq_true marked
  exact ⟨fun x _ ↦ decide_eq_true ((s.initial x j).trans_lt lt),
    fun _ dep ↦ decide_eq_true ((s.prior dep.lt).trans_lt lt)⟩

def repair (k : Nat) (i : Slot q) (t : Transcript (User m)) : Mask m q :=
  Neighborhood.merge (rosterLeast t.dag t.log i) (inter (before s u) (greatest q k t))

theorem repair_active : (repair s u k i t).row i = true :=
  Bool.or_eq_true_iff.mpr (.inl (rosterLeast_active ..))

theorem repair_rostered : (repair s u k i t).Rostered t.dag t.log :=
  union_rostered (rosterLeast_rostered _ _ _)
    (inter_rostered (before_rostered s u t) (greatest_rostered _ _ _))

theorem repair_free (free : ¬ Blocked k i t) : (repair s u k i t).OutsideWallet t.log k := by
  have sub := sub_greatest (rosterLeast_rostered t.dag t.log i)
    (not_not.mp (mt blocked_iff.mpr free))
  apply (greatest_iff (repair_rostered s u)).mpr
  exact ⟨fun b h ↦ (Bool.or_eq_true_iff.mp h).elim (sub.1 b) (fun a ↦ (Bool.and_eq_true_iff.mp a).2),
    fun j h ↦ (Bool.or_eq_true_iff.mp h).elim (sub.2 j) (fun a ↦ (Bool.and_eq_true_iff.mp a).2)⟩

theorem repair_value (a : Coord m q) :
    value (repair s u k i t) a = (value (rosterLeast t.dag t.log i) a ||
      (decide (s.place a < u) && value (greatest q k t) a)) := by
  cases a <;> rfl

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
