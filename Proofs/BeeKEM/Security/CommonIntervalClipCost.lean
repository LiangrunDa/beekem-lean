module

public import Proofs.BeeKEM.Security.CommonIntervalClipMain
public import Proofs.BeeKEM.Security.CommonCostAutoFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge

open Cost (Tick)
open Auto.Meter (Watch Kit Kits Fast)
open Compile.Source (byBits byBits_within cache cache_poly)

section Finite

variable {P : Suite} {I : Type} {n m q v : Nat}

def watcher (P : Suite) (n m : Nat) : Watch P n m Nat where
  start _ := ⟨0,1⟩
  stop z r := ⟨(counter P n m).stop z r,2⟩
  step z r y := ⟨(counter P n m).step z r y,3⟩

theorem watcher_value (P : Suite) (n m : Nat) :
    (watcher P n m).observer = counter P n m := rfl

theorem counter_bound {i z : Nat} (hit : (watcher P n m).Seen i z) : z ≤ i := by
  induction hit with
  | start => exact le_rfl
  | @after i z r _ _ y ih =>
    cases r <;> first | exact Nat.succ_le_succ ih | exact ih.trans (Nat.le_succ _)

def initial (q : Nat) (_ : Fin (q+2)) (_ : User m) : Tick Bool := ⟨false,1⟩

def rowAt (offset : Nat) (r : Fin (q+2)) (i : Slot q) : Tick Bool :=
  ⟨decide (offset+1 ≤ i.val ∧ i.val < r.val), 6⟩

theorem first (offset : Nat) (r : Fin (q+2)) (b : User m) :
    (initial q r b).value = ((endings m q offset).mask r).initial b := by
  cases r using Fin.cases <;> rfl

theorem at_row (m offset : Nat) (r : Fin (q+2)) (i : Slot q) :
    (rowAt offset r i).value = ((endings m q offset).mask r).row i := by
  cases r using Fin.cases with
  | zero => simp [rowAt, endings, ends, Interval.blank]
  | succ j =>
    rw [Bool.eq_iff_iff]
    simp only [rowAt, decide_eq_true_eq, Fin.val_succ, Nat.lt_succ_iff, endings,
      ends, Fin.cases_succ, row, Fin.le_iff_val_le_val]

def builder (m q offset : Nat) : Compile.Source (endings m q offset) :=
  byBits (initial q) (rowAt offset) (first offset) (at_row m offset)

theorem built (m q offset : Nat) : (builder m q offset).Within (cache m q 6) :=
  byBits_within _ _ _ _ (fun _ _ ↦ (show 1 ≤ 6 by decide)) (fun _ _ ↦ le_rfl)

def kit (P : Suite) (n q : Nat) (founder : I → Tick (User m)) :
    Kit P n m q (q+2) Nat I where
  mark t b := ⟨others (founder t).value b, (founder t).steps+3⟩
  load _ := ⟨watcher P n m, 1⟩
  menu := endings m q
  source := builder m q

def steps (m q v : Nat) := cache m q 6 + v + 3

theorem within {founder : I → Tick (User m)} (ready : ∀ t, (founder t).steps ≤ v) :
    (kit P n q founder).Within (steps m q v) := by
  have few : 3 ≤ steps m q v := Nat.le_add_left _ _
  refine ⟨fun t b ↦ Nat.add_le_add_right ((ready t).trans (Nat.le_add_left _ _)) 3,
    fun _ ↦ (show 1 ≤ 3 by decide).trans few, fun _ ↦ ?_, ?_⟩
  · exact ⟨fun _ ↦ (show 1 ≤ 3 by decide).trans few,
      fun _ _ _ _ _ ↦ (show 2 ≤ 3 by decide).trans few, fun _ _ _ _ _ _ _ ↦ few⟩
  exact fun offset r ↦ (built m q offset r).trans
    ((Nat.le_add_right _ v).trans (Nat.le_add_right _ 3))

end Finite

variable {P : Nat → Suite} {I : Nat → Type} {bits m q v : Nat → Nat}

def suite (P : Nat → Suite) (bits q : Nat → Nat) (founder : ∀ z, I z → Tick (User (m z))) :
    Kits P (fun _ ↦ Nat) I bits m q (fun z ↦ q z+2) :=
  fun z _ ↦ kit (P z) (bits z) (q z) (founder z)

theorem scheme (founder : ∀ z, I z → Tick (User (m z))) :
    Auto.Meter.scheme (suite P bits q founder) =
      program P bits q (fun z t ↦ (founder z t).value) := rfl

theorem fast (pm : PolyBound m) (pq : PolyBound q) (pv : PolyBound v)
    {founder : ∀ z, I z → Tick (User (m z))} (ok : ∀ z t, (founder z t).steps ≤ v z) :
    Fast (suite P bits q founder) :=
  ⟨_, ((cache_poly pm pq (PolyBound.const 6)).add pv).add (PolyBound.const 3),
    fun z _ _ ↦ within (ok z)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span.Charge
