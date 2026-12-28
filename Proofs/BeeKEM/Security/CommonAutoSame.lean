module

public import Proofs.BeeKEM.Security.CommonAutoObserver

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (mark : User m → Bool) (B : Observer P n m X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t t' : Nat → Bits n) (w w' : Nat → Bool) (k : Nat)

theorem actual_eq (j : Nat) (s : Public.State (User m) P) (r : Request (User m))
    (ordinary : barrier mark r = false) :
    actual D f x t w k j s r = actual D f x t' w' k j s r := by
  cases r with
  | challenge => contradiction
  | _ => simp only [actual,Public.responseAt]

theorem scan_same (j : Nat) (s : Public.State (User m) P) (z : X) (a : Continuation P n m) :
    scan mark B z (follow D f x t w k j s a).1 =
      scan mark B z (follow D f x t' w' k j s a).1 := by
  induction a generalizing z s j with
  | stop => rfl
  | ask r next ih =>
    simp only [follow, scan]
    by_cases off : barrier mark r = false
    · simp only [actual_eq mark D f x t t' w w' k j s r off, ih]
    · simp [Bool.eq_true_of_not_eq_false off]

theorem position_same (A : Player P n m) :
    position mark B D f x t w k A = position mark B D f x t' w' k A :=
  scan_same mark B D f x t t' w w' k 0 (none,∅) _ _

def summary (A : Player P n m) : X × Nat :=
  position mark B D f x (fun _ _ ↦ false) (fun _ ↦ false) k A

theorem summary_eq (A : Player P n m) :
    summary mark B D f x k A =
      (selected (opening mark B A) D f x t w k, depthOf D f x t w k (opening mark B A)) :=
  (position_same mark B D f x _ t _ w k A).trans (position_eq mark B D f x t w k A)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
