module

public import Proofs.BeeKEM.Security.LotteryCostClass
public import Proofs.BeeKEM.Security.LotteryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open Cost (Tick ViewBound)
open IdealSecret
open Select.Meter (Classifier)
open Meter.Actor (Tagged select extra perform perform_value perform_steps)

variable {P : Suite} {σ : Type} {n m q k h L M p u : Nat}

structure Program (J : Design m q k L M) where
  build : Slot q → Fin L → Tick (Mask m q)
  test : Slot q → Fin L → Transcript (User m) → Tick Bool
  build_value : ∀ i r, (build i r).value = J.mask i r
  test_value : ∀ i r t, (test i r t).value = (J.ok t && J.choose i t r)

namespace Program

variable {J : Design m q k L M} (U : Program J)

structure Within (p : Nat) : Prop where
  build : ∀ i r, (U.build i r).steps ≤ p
  test : ∀ i r t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (U.test i r t).steps ≤ p

def classifier (r : Fin L) : Classifier (plan J r).part where
  run i t := (U.test i r t).map fun b ↦ if b then 1 else 0
  correct i t := by simp only [Tick.map, U.test_value, plan]

theorem classifier_steps (r : Fin L) (cost : U.Within p) :
    (U.classifier r).Within (p+1) :=
  fun i t len views ↦ Nat.succ_le_succ (cost.test i r t len views)

variable (i : Slot q) (r : Fin L)

def cached (J : Design m q k L M) (i : Slot q) (r : Fin L)
    (a : Mask m q) (ok : a.row i = true) : Plan m q 2 where
  part := (plan J r).part
  mask j _ := if j = i then a else ⟨fun _ ↦ true, fun _ ↦ true⟩
  active j _ := by
    split
    · subst j
      exact ok
    · rfl

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (A : Tagged P m n q σ) (pad : Bits n)
    (j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

def replay : Tick Bool :=
  let row := U.build i r
  have live : row.value.row i = true := by
    rw [show row.value = J.mask i r from U.build_value i r]
    exact J.active i r
  let chosen := cached J i r row.value live
  let run := perform chosen (U.classifier r) hh g fill k A pad i 1 j b pool w aux vs d
  ⟨run.value, run.steps + row.steps + 4⟩

theorem replay_value :
    (U.replay i r hh g fill A pad j b pool w aux vs d).value =
      (Meter.perform (plan J r) (U.classifier r) hh g fill k (select A)
        pad i 1 j b pool w aux vs d).value := by
  rw [← perform_value]
  simp only [replay, perform, Meter.Actor.begin, cached, plan, ite_true, U.build_value]
  rfl

def bound (m q h p u : Nat) :=
  Meter.bound q h (Wide.count m q h) (p+1) + extra q u + p + 4

theorem replay_steps (cost : U.Within p) (price : Meter.Actor.Fits A u) :
    (U.replay i r hh g fill A pad j b pool w aux vs d).steps ≤ bound m q h p u := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add _ (cost.build i r)
  exact perform_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price (U.classifier_steps r cost)

end Program
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
