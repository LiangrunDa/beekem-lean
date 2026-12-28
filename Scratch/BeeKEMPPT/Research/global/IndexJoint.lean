import Scratch.BeeKEMPPT.Research.global.IndexSplit

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type}

abbrev Family (σ : Type) := ℕ → ℕ → Projection.Stages σ
abbrev Saved (σ : Type) := (ℕ × ℕ) × Word × σ

def digits (q : ℕ) := Nat.log 2 (q+2) + 1
def window (q : ℕ) (w : Word) := min (q+1) (ofBits w) + 1
def slot (q : ℕ) (w : Word) := min q (ofBits w)

def size (S : Setup P bits) (D N q L : ℕ → ℕ) (z : ℕ) : ℕ :=
  digits (q z) + (digits (q z) + (L z + (L z + refSize S D N z)))

def signal (S : Setup P bits) (C : PPT.Local) (D N L : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (w : Word) : Bool × Bool :=
  reference S C D N A z (w.take (L z)) (refTape S D N z (w.drop (L z)))

def calibrate (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ) :
    Projection.Stages (Saved σ) where
  plan x :=
    let z := x.1
    let v := segments (digits (q z)) (digits (q z)) (L z) x.2.1
    let k := window (q z) v.1
    let i := slot (q z) v.2.1
    let t := (A k i).plan (z,v.2.2.1,x.2.2)
    (((k,i),v.2.2.2,t.1),t.2)
  run x :=
    let s := x.2.1
    let a := A s.1.1 s.1.2
    orient (signal S p.program D N L a x.1 s.2.1) (a.run (x.1,s.2.2,x.2.2))

theorem signal_law (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) :
    (𝔼 t : Bits (L z + refSize S D N z),
      diff (signal S p.program D N L A z (List.ofFn t))) =
      Projection.mean S W D N A L z hd := by
  refine (two (L z) (refSize S D N z) (fun ω w =>
    diff (reference S p.program D N A z ω (refTape S D N z w)))).trans ?_
  exact expect_congr rfl fun u _ => refTape_law p D N A z hd (List.ofFn u)

theorem calibrated_gap (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) (t : Word) :
    let v := segments (digits (q z)) (digits (q z)) (L z) t
    let a := A (window (q z) v.1) (slot (q z) v.2.1)
    Projection.gap S W D N (calibrate p D N L A) z t hd =
      diff (signal S p.program D N L a z v.2.2.2) * Projection.gap S W D N a z v.2.2.1 hd := by
  dsimp only
  rw [← refTape_law p, ← refTape_law p, mul_expect]
  refine expect_congr rfl fun y _ => ?_
  exact orient_diff _ _ _

theorem square (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) :
    Projection.mean S W D N (calibrate p D N L A) (size S D N q L) z hd =
      𝔼 x : Bits (digits (q z)), 𝔼 y : Bits (digits (q z)),
        (Projection.mean S W D N
          (A (window (q z) (List.ofFn x)) (slot (q z) (List.ofFn y))) L z hd)^2 := by
  unfold Projection.mean
  simp_rw [calibrated_gap p D N L A z hd]
  let g := fun v : Word × Word × Word × Word =>
    let a := A (window (q z) v.1) (slot (q z) v.2.1)
    diff (signal S p.program D N L a z v.2.2.2) * Projection.gap S W D N a z v.2.2.1 hd
  refine (four (digits (q z)) (digits (q z)) (L z) (L z + refSize S D N z) g).trans ?_
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  let a := A (window (q z) (List.ofFn x)) (slot (q z) (List.ofFn y))
  change (𝔼 ω : Bits (L z), 𝔼 t : Bits (L z + refSize S D N z),
    diff (signal S p.program D N L a z (List.ofFn t)) *
      Projection.gap S W D N a z (List.ofFn ω) hd) = _
  simp_rw [← expect_mul, signal_law p D N L a z hd]
  rw [← mul_expect, pow_two]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
