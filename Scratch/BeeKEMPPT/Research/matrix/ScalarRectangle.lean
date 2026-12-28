import Scratch.BeeKEMPPT.ScalarLift

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
open IdealSecret PPT PPT.Frontier Finset Record
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

def sign (s : Bool) : ℝ := if s then 1 else -1

def order {X : Type} (s : Bool) (x y : X) : X × X :=
  if s then (x,y) else (y,x)

def mixed {X Y : Type} (g : X → Y → ℝ) (x : X × X) (y : Y × Y) : ℝ :=
  ((g x.1 y.1 - g x.1 y.2) - (g x.2 y.1 - g x.2 y.2)) / 2

theorem orient {X Y : Type} (g : X → Y → ℝ) (x x' : X) (y y' : Y) (s t : Bool) :
    2 * (sign s * sign t * mixed g (order s x x') (order t y y')) =
    (g x y - g x y') - (g x' y - g x' y') := by
  cases s <;> cases t <;> simp only [sign, order, mixed, Bool.false_eq_true, ↓reduceIte] <;> ring

section Finite
variable {P : Suite} {b c l : ℕ} (e : P.DK ≃ Bits b)
    (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins) (obs : Observe P)
    (a f m q : P.PK × P.SK)

def independent (k : Bits b) (r : Bits c) : ℝ :=
  let ct := P.enc (e.symm k) m.2 (coin r)
  let g := obs a f.1 m.1 q.1 ct
  g (P.share q.1 m.2) - 𝔼 u, g (e.symm u)

def sample (r : Bits c) (k : Bits b) (r' : Bits c) (u : Bits b) (s t : Bool) : ℝ :=
  let x := P.enc (P.share a.1 f.2) m.2 (coin r)
  let x' := P.enc (e.symm k) m.2 (coin r')
  let y := P.share q.1 m.2
  let y' := e.symm u
  sign s * sign t * mixed (obs a f.1 m.1 q.1) (order s x x') (order t y y')

def cell : ℝ := 𝔼 r, 𝔼 k, 𝔼 r', 𝔼 u, 𝔼 s, 𝔼 t, sample e coin obs a f m q r k r' u s t

theorem cell_law :
    2 * cell e coin obs a f m q =
      (𝔼 r, trial e coin obs a f m q r) - 𝔼 k, 𝔼 r', independent e coin obs a f m q k r' := by
  simp only [cell, mul_expect, sample, orient, expect_sub_distrib, Fintype.expect_const,
    trial, independent]

def fair : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, 𝔼 k, 𝔼 r,
    independent e coin obs (pair i) (pair j) (pair x) (pair y) k r

def tensor : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, cell e coin obs (pair i) (pair j) (pair x) (pair y)

theorem tensor_law : 2 * tensor e pair coin obs = oneMean e pair coin obs - fair e pair coin obs := by
  unfold tensor
  simp only [mul_expect, cell_law, expect_sub_distrib, oneMean, fair]

end Finite

variable {P : ℕ → Suite} {bits : ℕ → ℕ}
    (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (r : ℕ → ℕ) (z : ℕ)

def replaced : ℝ :=
  𝔼 u : Bits (r z), fair (S.key z) (fun t ↦ ((S.pairs z).run t).value)
    (fun t ↦ ((S.coins z).run t).value) (observe S W Z z (List.ofFn u))

def correlation : ℝ :=
  𝔼 u : Bits (r z), tensor (S.key z) (fun t ↦ ((S.pairs z).run t).value)
    (fun t ↦ ((S.coins z).run t).value) (observe S W Z z (List.ofFn u))

theorem mean_law : 2 * correlation S W Z r z = mean S W Z r z - replaced S W Z r z := by
  simp only [correlation, mul_expect, tensor_law, expect_sub_distrib, mean, raw, replaced]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
