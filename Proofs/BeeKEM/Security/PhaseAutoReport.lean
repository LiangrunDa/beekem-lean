module

public import Proofs.BeeKEM.Security.PhaseAutoError
public import Proofs.BeeKEM.Security.PhaseWindowCausal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto

variable {X : Type} {P : Suite} {n m q h L lo hi : Nat}
variable (mark : User m → Bool) (B : Observer P n m X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (k hi : Nat) (p : Fin lo → Bits n)

def inspect (s : Public.State (User m) P) (z : X) (j : Nat) : Continuation P n m → X × Nat
  | .stop _ => (z,0)
  | .ask r next =>
    let u := send lo hi j r
    if barrier mark u || B.stop z u then (z,0)
    else
      let a := actual D f x (fun _ _ ↦ false) (fun _ ↦ false) k 0 s u
      let v := inspect a.1 (B.step z u a.2) (j+r.cost) (next (respond p j r a.2))
      (v.1,max (required q s u) v.2)

def report (A : Wide.Player P n m) : X × Nat :=
  inspect mark B D f x k hi p (none,∅) (B.start (D.initial x)) 0
    (A (.inl (.ready (D.initial x))))

theorem ordinary (y : Nat → Bits n) (w : Nat → Bool) (c : Nat)
    (s : Public.State (User m) P) (r : Request (User m))
    (ok : barrier mark r = false) :
    actual D f x y w k c s r = actual D f x (fun _ _ ↦ false) (fun _ ↦ false) k 0 s r := by
  cases r with
  | challenge => contradiction
  | _ => simp only [Prefix.actual,Public.responseAt]

theorem scan_eq_inspect (y : Nat → Bits n) (w : Nat → Bool) (c : Nat)
    (s : Public.State (User m) P) (g : Seen (User m) P) (qs : List (Query (User m)))
    (z : X) (j : Nat) (a : Continuation P n m) :
    scan mark B z (follow D f x y w k c s (wrap k hi p g qs j a)).1 =
      inspect mark B D f x k hi p s z j a := by
  induction a generalizing c s g qs z j with
  | stop => rw [wrap,follow,inspect]; rfl
  | ask r next ih =>
    simp only [wrap,follow,scan,inspect]
    split
    · rfl
    · rename_i no
      have ok : barrier mark (send lo hi j r) = false := by
        cases eq : barrier mark (send lo hi j r) <;> simp_all
      simp only [ordinary mark D f x k y w c s _ ok,ih]

theorem position_report (A : Wide.Player P n m) (y : Nat → Bits n) (w : Nat → Bool) :
    position mark B D f x y w k (player k hi p A) = report mark B D f x k hi p A :=
  scan_eq_inspect mark B D f x k hi p y w 0 (none,∅) none [] _ 0
    (A (.inl (.ready (D.initial x))))

theorem summary_report (A : Wide.Player P n m) :
    summary mark B D f x k (player k hi p A) = report mark B D f x k hi p A :=
  position_report mark B D f x k hi p A _ _

end Proofs.BeeKEM.Security.Live.Phase.Auto
