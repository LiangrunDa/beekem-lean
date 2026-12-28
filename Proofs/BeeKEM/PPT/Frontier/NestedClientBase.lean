module

public import Proofs.BeeKEM.PPT.Frontier.EndAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

namespace NestedClient

def prepend (w : Word) (a : Driver) : Driver :=
  { a with boot := fun x ↦ a.boot (pair w x) }

def drive (wrap : Driver → Driver) (a : Driver) : Driver :=
  { wrap a with boot := fun x ↦ (wrap (prepend (left x) a)).boot x }

def localBound (bound : Nat → Nat) (k n : Nat) := bound (2*max k n+1+n)

def budget (bound : Nat → Nat) (n : Nat) := bound (2*n+1+n)

theorem budget_poly {bound : Nat → Nat} (hb : PolynomiallyBounded bound) :
    PolynomiallyBounded (budget bound) :=
  hb.comp (show PolynomiallyBounded (fun n : Nat ↦ 2*n+1+n) by fun_prop)

theorem local_eq (bound : Nat → Nat) {k n : Nat} (le : k ≤ n) :
    localBound bound k n = budget bound n := by
  rw [localBound, max_eq_right le, budget]

variable {X R τ : Type} {a : Driver} {V : Actor X R τ} {req : Request X → Word}
    {start reply : R → Word} {e : τ → Word} {d k n i : Nat} {s : τ}
    {bound cost : Nat → Nat}

theorem enlarge (k : Nat) (live : Limited V start reply n i s) :
    Limited V (windowInput k ∘ start) reply (2*max k n+1+n) i s := by
  induction live with
  | boot y h =>
    apply Limited.boot
    simp only [Function.comp_apply, windowInput, size_pair, size_unary]
    omega
  | after _ ask y h ih => exact .after ih ask y (by omega)

theorem window_le (live : Limited V (windowInput k ∘ start) reply n i s) : k ≤ n := by
  induction live with
  | boot y h =>
    simp only [Function.comp_apply, windowInput, size_pair, size_unary] at h
    omega
  | after _ _ _ _ ih => exact ih

theorem fixed (ok : Acts a V req (windowInput k ∘ start) reply e d bound) :
    Acts (prepend (encUnary k) a) V req start reply e d (localBound bound k) where
  boot := ok.boot
  move := ok.move
  resume := ok.resume
  size _ _ _ live le := ok.size _ _ _ (enlarge k live) le

theorem nested (wrap : Driver → Driver)
    (ok : Acts (wrap (prepend (encUnary k) a)) V req (windowInput k ∘ start) reply e d bound)
    (move : (wrap a).move = (wrap (prepend (encUnary k) a)).move)
    (resume : (wrap a).resume = (wrap (prepend (encUnary k) a)).resume)
    (size : ∀ n, k ≤ n → bound n = cost n) :
    Acts (drive wrap a) V req (windowInput k ∘ start) reply e d cost where
  boot y := by
    simp only [drive, Function.comp_apply, windowInput, left_pair]
    exact ok.boot y
  move i s live le := by
    simp only [drive, move]
    exact ok.move i s live le
  resume i s live lt r go y := by
    simp only [drive, resume]
    exact ok.resume i s live lt r go y
  size n i s live le := (ok.size n i s live le).trans_eq (size n (window_le live))

end NestedClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
