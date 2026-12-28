module

public import Proofs.BeeKEM.Security.PhaseLearningClosureFeasible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k : Nat}

variable (C : Plan m q B W) (pool : Set (Trace m)) (k : Nat) (v : Trace m)

def test (Y : Fin t → Trace m) : Bool :=
  Scan.outsideWallet (early v (selectMask C (data C Y).train.online v)) v.log k

theorem test_iff (Y : Fin t → Trace m) :
    test C k v Y = true ↔ (early v (selectMask C (model C Y) v)).OutsideWallet v.log k := by
  rw [test,Labeling.train_eq,Scan.outsideWallet_iff]
  rfl

def Local : Prop :=
  ∀ v ∈ pool, Game.Accept k true v → ∀ t ≤ q+2, ∀ Y : Fin t → Trace m,
    (∀ j, Y j ∈ pool ∧ C.group (Y j) = C.group v) → test C k v Y = true

def entire : Labeling pool m q B :=
  C.field.data Subtype.val (C.group ∘ Subtype.val) (Common.all m)

variable {C k pool v}

theorem Feasible.local_test (ok : Feasible C k pool) : Local C pool k := by
  obtain ⟨D,good⟩ := ok
  intro v hv score t _ Y pass
  have sub := good.below (Y := Y) (fun i ↦ (pass i).1) v
  exact (test_iff C k v Y).mpr (((good v hv).2 score).down sub.1 sub.2)

theorem Local.smallest (ok : Local C pool k) :
    Solves C k pool (entire C pool).smallest := by
  intro v hv
  let S := entire C pool
  refine ⟨S.closed_smallest ⟨v,hv⟩,?_⟩
  intro score x view leak
  have part {d : Nat} (short : d ≤ q+2) (f : Fin d → pool)
      (same : ∀ j, S.group (f j) = C.group v) :=
    (test_iff C k v (Subtype.val ∘ f)).mp
      (ok v hv score d short _ (fun j ↦ ⟨(f j).property,same j⟩))
  constructor
  · intro on
    have need := (S.initial_iff (C.group v) x).mp on
    obtain ⟨d,short,f,same,wit⟩ := need.support
    exact (part short f same x view leak).1 (((S.sample f).initial_iff _ _).mpr wit)
  intro s on
  obtain ⟨pre,mark⟩ := early_row.mp on
  have need := (S.read_iff (C.group v) s (C.field.cut s v.log)).mp mark
  obtain ⟨d,short,f,same,wit⟩ := need.support
  apply (part (by omega) f same x view leak).2 s
  exact early_row.mpr ⟨pre,((S.sample f).read_iff _ _ _).mpr wit⟩

theorem feasible_iff : Feasible C k pool ↔ Local C pool k :=
  ⟨Feasible.local_test,fun ok ↦ ⟨_,ok.smallest⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
