module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDispatchGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Phase.Private.Single

variable (C : Policy m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def retained (x : Draw P m q h) (t : Transcript (User m)) :=
  Fold.retained (C.atLog t) test hh k i x t ∧ (C.atLog t).OutsideWallet t.log k

theorem on_cell (x : Draw P m q h) (t : Transcript (User m)) (y : Rows q) :
    Fold.retained (C.mask y) (ballot C test k y) hh k i x t ↔
      retained C test hh k i x t ∧ C.rows t = y := by
  constructor
  · rintro ⟨hit,high,ok⟩
    obtain ⟨rfl,free,yes⟩ := (ballot_iff C test k y t).mp hit
    exact ⟨⟨⟨yes,high,ok⟩,free⟩,rfl⟩
  rintro ⟨⟨⟨yes,high,ok⟩,free⟩,rfl⟩
  exact ⟨(ballot_iff C test k _ _).mpr ⟨rfl,free,yes⟩,high,ok⟩

variable (fill : P.SK) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem split (b : Bool) :
    Groups.originalRate hh K e f k A S (retained C test hh k i) b =
      ∑ y : Rows q, Groups.originalRate hh K e f k A S
        (Fold.retained (C.mask y) (ballot C test k y) hh k i) b := by
  let u := fun y ↦ Fold.retained (C.mask y) (ballot C test k y) hh k i (P := P)
  have eq : retained C test hh k i (P := P) = fun x t ↦ ∃ y, u y x t := by
    funext x t
    simp only [u,on_cell]
    exact propext ⟨fun yes ↦ ⟨_,yes,rfl⟩,fun ⟨_,yes,_⟩ ↦ yes⟩
  rw [eq]
  exact Fold.union hh K e f k A S u (fun x t l r hl hr ↦
    ((on_cell C test hh k i x t l).mp hl).2.symm.trans
      ((on_cell C test hh k i x t r).mp hr).2) b

theorem transpose {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (f : I → J → L → Bool → ℝ) :
    (∑ x, ∑ j, ∑ l, diff (f x j l)) =
      ∑ j, ∑ l, diff (fun b ↦ ∑ x, f x j l b) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [diff,Finset.sum_sub_distrib]

theorem positive (pos : ∀ t, test t = true → t.guess = true) (y : Rows q)
    (t : Transcript (User m)) (yes : ballot C test k y t = true) : t.guess = true :=
  pos _ ((ballot_iff C test k y t).mp yes).2.2

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
