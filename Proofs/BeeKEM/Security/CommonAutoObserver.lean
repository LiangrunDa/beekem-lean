module

public import Proofs.BeeKEM.Security.CommonAutoHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

structure Observer (P : Suite) (n m : Nat) (X : Type) where
  start : Initial P m → X
  stop : X → Request (User m) → Bool
  step : X → Request (User m) → Response P n m → X

variable (mark : User m → Bool) (B : Observer P n m X)

def barrier : Request (User m) → Bool
  | .challenge .. => true
  | .compromise u => mark u
  | _ => false

def compile (z : X) : Continuation P n m → Guide P n m X
  | .stop _ => .done z
  | .ask r next =>
    if barrier mark r || B.stop z r then .done z
    else .ask r fun y ↦ compile (B.step z r y) (next y)

def opening (A : Player P n m) : Opening P n m X :=
  fun a ↦ compile mark B (B.start a) (A (.inl (.ready a)))

def scan (z : X) : History P n m → X × Nat
  | [] => (z,0)
  | a :: tail =>
    if barrier mark a.request || B.stop z a.request then (z,0)
    else
      let v := scan (B.step z a.request a.reply) tail
      (v.1, max a.width v.2)

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

theorem allowed (j : Nat) (s : Public.State (User m) P) (z : X) (a : Continuation P n m) :
    Allowed mark D f x t w k j s (compile mark B z a) := by
  induction a generalizing z s j with
  | stop => trivial
  | ask r next ih =>
    rw [compile]
    split
    · trivial
    · rename_i ok
      have first : barrier mark r = false := by
        cases eq : barrier mark r <;> simp_all
      refine ⟨?_, ih _ _ _ _⟩
      cases r <;> simp_all [barrier, RequestOK]

theorem readable (A : Player P n m) :
    CanRead mark D f x t w k (opening mark B A) :=
  allowed mark B D f x t w k 0 (none,∅) _ _

theorem scan_eq (j : Nat) (s : Public.State (User m) P) (z : X) (a : Continuation P n m) :
    scan mark B z (follow D f x t w k j s a).1 =
      (Guide.visit D f x t w k j s (compile mark B z a),
        depth D f x t w k j s (compile mark B z a)) := by
  induction a generalizing z s j with
  | stop => rfl
  | ask r next ih =>
    rw [follow, compile]
    dsimp only
    rw [scan]
    dsimp only
    split
    · rfl
    · simp only [ih, Guide.visit, depth]

def position (A : Player P n m) : X × Nat :=
  scan mark B (B.start (D.initial x)) (run D f x t w k A).1

theorem position_eq (A : Player P n m) :
    position mark B D f x t w k A =
      (selected (opening mark B A) D f x t w k, depthOf D f x t w k (opening mark B A)) :=
  scan_eq mark B D f x t w k 0 (none,∅) _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
