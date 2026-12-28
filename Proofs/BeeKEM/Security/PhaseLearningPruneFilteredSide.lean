module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredCover
public import Proofs.BeeKEM.Security.PhaseLearningPruneRemainder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => Joint.run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Joint (Pair)

variable (C : Plan m q B W) (Y : Fin w → Pair m)

noncomputable def outside : ℝ :=
  diff (Residual.rate (possible q k) G f (fun x ↦ A (Derived.tags x)) k (draws S m q h))

variable {k G f A S C Y}

theorem side_bound (pos : 0 < w) (s : Fin (w^t)) (b : Bool) :
    let i := Joint.omitted k G f A
      (Policy.profile (fun _ ↦ Prune.train k (plan C) Y pos t s.val)) b
    let e := Residual.event (possible q k) G f (fun x ↦ A (Derived.tags x)) k b
    (ν).real e ≤ (ν).real i ∧ (ν).real i ≤ (ν).real e +
      (ν).real (τ ⁻¹' reject C.field k (code (plan C) k (list Y s))) := by
  simp_rw [Prune.train_eq pos]
  constructor
  · refine measureReal_mono ?_
    rintro ω ⟨scored,bad⟩
    refine ⟨scored,?_⟩
    rintro ⟨i,ok⟩
    have yes : possible q k (τ ω b) = true := Common.clear_iff.mpr ⟨_,ok⟩
    exact Bool.false_ne_true (bad.symm.trans yes)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro ω ⟨scored,miss⟩
  cases keep : possible q k (τ ω b) with
  | false => exact Or.inl ⟨scored,keep⟩
  | true =>
    refine Or.inr ⟨b,scored,keep,?_⟩
    rintro ⟨i,right⟩
    exact miss ⟨i,((between_iff k).mp right).valid (Prune.actual ω b)⟩

theorem balance_bound (pos : 0 < w) (s : Fin (w^t)) :
    |Joint.balance k G f A S (Policy.profile (fun _ ↦ Prune.train k (plan C) Y pos t s.val)) -
      outside k G f A S| ≤ (ν).real (τ ⁻¹' reject C.field k (code (plan C) k (list Y s))) := by
  have yes := side_bound (k := k) (G := G) (f := f) (A := A) (S := S) (C := C) (Y := Y) pos s true
  have no := side_bound (k := k) (G := G) (f := f) (A := A) (S := S) (C := C) (Y := Y) pos s false
  simp only [Joint.balance,outside,diff,Residual.rate,abs_le]
  constructor <;> linarith only [yes.1,yes.2,no.1,no.2]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
