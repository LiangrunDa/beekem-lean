module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {l : Nat} {qs ys : List (Query (User m))}
    {t y : Transcript (User m)} {use : Common.Access m}

theorem decision_weakens (change : List.Forall₂ Weakens qs ys) (i : Wide.Slot q) (z : Bool) :
    decision i z qs = decision i z ys := by
  induction change generalizing z with
  | nil => rfl
  | cons h _ ih =>
    rw [decision_cons,decision_cons]
    cases h with
    | same => rw [ih]
    | hide => exact ih false

theorem same_mask (change : List.Forall₂ Weakens t.log y.log) (q l : Nat) :
    (program m q (l+5)).plan.selected 0 t = (program m q (l+5)).plan.selected 0 y := by
  have same : (program m q (l+5)).plan.decisions 0 t =
      (program m q (l+5)).plan.decisions 0 y := by
    funext i
    exact congrArg (decide (i.val+1 ≤ l+5) || ·) (decision_weakens change i false)
  rw [RowPlan.selected,RowPlan.selected,same]

theorem smaller (change : List.Forall₂ Weakens qs ys)
    (target : Common.Targets use ys i) : Common.Targets use qs i := by
  obtain ⟨⟨a,c,read,hit⟩,x,upd⟩ := target
  exact ⟨⟨a,c,read,(changes change).original hit⟩,x,(changes change).update.mp upd⟩

theorem weakened (change : List.Forall₂ Weakens t.log y.log) (dag : y.dag = t.dag)
    (ok : Common.ValidMask use k t ((program m q (l+5)).plan.selected 0 t)) :
    Common.ValidMask use k y ((program m q (l+5)).plan.selected 0 y) := by
  rw [← same_mask change q l]
  refine ⟨fun i hit ↦ ok.1 _ (smaller change hit),?_,
    (outsideWallet_iff change _ _).mp ok.2.2⟩
  rw [dag]
  exact (rostered_iff change _ _).mp ok.2.1

theorem segments (lo hi : Nat) (good : (a :: b :: xs).Nodup) (mem : xs.length+5 ∈ s)
    (log : t.log = history a b xs s rs)
    (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    ((program m q (xs.length+5)).plan.earliest (by decide) k use).ok (clip lo hi t) = true := by
  apply (RowPlan.earliest_iff ..).mpr
  exact ⟨0,weakened (window_weakens lo hi t.log) rfl (cover good mem log real safe)⟩

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
