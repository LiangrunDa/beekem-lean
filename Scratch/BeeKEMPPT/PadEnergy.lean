import Scratch.BeeKEMPPT.PadBias
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r u : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool)

open Finset

variable (z : ℕ) (k j : Bits (bits z)) (x : Tape S z) (t : Coins S z)

theorem bias_sq (h : Bits (extra S u z)) :
    let a := cut (u z) ((S.pairs z).length + bits z) h
    let b := cut (S.pairs z).length (bits z) a.2
    bias S W (squared p T u) z (List.ofFn h) k j x t =
      signed S W T z (List.ofFn a.1) k j x t b.1 b.2 *
        bias S W T z (List.ofFn a.1) k j x t := by
  simp only [bias_eq,signed_sq,mul_expect]

theorem cut_mean {a b : ℕ} (f : Bits a × Bits b → ℝ) :
    (𝔼 h, f (cut a b h)) = 𝔼 i, 𝔼 j, f (i,j) :=
  (Fintype.expect_equiv (cut a b) _ f fun _ ↦ rfl).trans (uniform_product f)

theorem tape_sq (u : ℕ → ℕ) :
    (𝔼 h : Bits (extra S u z), bias S W (squared p T u) z (List.ofFn h) k j x t) =
      𝔼 a : Bits (u z), (bias S W T z (List.ofFn a) k j x t)^2 := by
  simp only [bias_sq]
  let f := fun (a : Bits (u z)) (b : Tape S z × Bits (bits z)) ↦
    signed S W T z (List.ofFn a) k j x t b.1 b.2 * bias S W T z (List.ofFn a) k j x t
  refine (cut_mean (a := u z) (b := (S.pairs z).length + bits z)
    (fun h ↦ f h.1 (cut (S.pairs z).length (bits z) h.2))).trans ?_
  refine expect_congr rfl fun a _ ↦ (cut_mean (f a)).trans ?_
  simp only [f,← expect_mul,bias_eq,pow_two]

theorem at_bias (ω : Word) :
    atKeys S W T z ω k j = 𝔼 i, 𝔼 c, bias S W T z ω k j i c :=
  expect_congr rfl fun _ _ ↦ expect_comm _ _ _

def table (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ)
    (z : ℕ) (k j : Bits (bits z)) : ℝ :=
  𝔼 ω : Bits (u z), atKeys S W T z (List.ofFn ω) k j

def energy (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ)
    (z : ℕ) (k j : Bits (bits z)) : ℝ :=
  𝔼 i, 𝔼 c, 𝔼 ω : Bits (u z), (bias S W T z (List.ofFn ω) k j i c)^2

theorem table_eq (u : ℕ → ℕ) :
    table S W T u z k j =
      𝔼 i, 𝔼 c, 𝔼 ω : Bits (u z), bias S W T z (List.ofFn ω) k j i c := by
  simp only [table,at_bias]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

theorem energy_eq (u : ℕ → ℕ) :
    table S W (squared p T u) (extra S u) z k j = energy S W T u z k j := by
  rw [table_eq,energy]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ tape_sq p T z k j _ _ u

theorem together_eq (u : ℕ → ℕ) :
    together S W T u z = 𝔼 a, table S W T u z a a := expect_comm _ _ _

theorem apart_eq (u : ℕ → ℕ) :
    apart S W T u z = 𝔼 a, 𝔼 b, table S W T u z a b := by
  unfold apart table
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
