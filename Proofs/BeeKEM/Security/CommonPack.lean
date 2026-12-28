module

public import Proofs.BeeKEM.Security.CommonFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

structure Input (P : Suite) (n m q h : Nat) where
  pool : Index m q h → P.PK
  side : Plain.Reserve P n m q h
  tags : Slot q → P.PK
  frames : Fin h → Version P
  keys : Fin h → Bits n

abbrev Test (P : Suite) (n m q h L : Nat) :=
  Slot q → Bool → Fin L → Input P n m q h → Bool

structure Decoder (P : Suite) (n m q h L B : Nat) where
  group : Slot q → Bool → Fin L → Fin B
  solve : Slot q → Bool → Fin B → Input P n m q h → Option (Fin L)

variable (R : Decoder P n m q h L B) (F : Test P n m q h L)
    (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h)

def Complete : Prop :=
  ∀ j b r v, F j b r v = true → R.solve j b (R.group j b r) v = some r

def run : Bool :=
  match R.solve j b i v with
  | none => false
  | some r => decide (R.group j b r = i) && F j b r v

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem run_yes (ok : Complete R F) :
    run R F j b i v = true ↔ ∃ r, R.group j b r = i ∧ F j b r v = true := by
  constructor
  · unfold run
    split
    · simp
    · intro pass
      rw [Bool.and_eq_true,decide_eq_true_eq] at pass
      exact ⟨_,pass⟩
  · rintro ⟨r,rfl,yes⟩
    simp [run,ok j b r v yes,yes]

theorem group_sum (ok : Complete R F) :
    bit (run R F j b i v) =
      ∑ r, if R.group j b r = i then bit (F j b r v) else 0 := by
  cases ans : run R F j b i v with
  | false =>
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    split
    · have bad : F j b r v = false :=
        Bool.eq_false_iff.mpr fun yes ↦ Bool.false_ne_true
          (ans.symm.trans ((run_yes _ _ _ _ _ _ ok).mpr ⟨r,‹_›,yes⟩))
      simp [bad,bit]
    · rfl
  | true =>
    obtain ⟨r,hr,yes⟩ := (run_yes _ _ _ _ _ _ ok).mp ans
    rw [Finset.sum_eq_single r,ite_eq_left hr,yes]
    · intro t _ ne
      split
      · have bad : F j b t v = false := by
          apply Bool.eq_false_iff.mpr
          intro hp
          have same := ok j b t v hp
          rw [‹R.group j b t = i›,← hr,ok j b r v yes] at same
          exact ne (Option.some.inj same.symm)
        simp [bad,bit]
      · rfl
    · simp

theorem total (ok : Complete R F) :
    ∑ i, bit (run R F j b i v) = ∑ r, bit (F j b r v) := by
  simp only [group_sum R F j b _ v ok]
  rw [Finset.sum_comm]
  simp

def active (J : Design m q k L M) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) : Test P n m q h L :=
  fun j b r v ↦
    (J.mask r).row j && Common.observe (cell J r) hh g fill k pad j b v.pool v.side
      (A v.tags) v.frames v.keys

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
