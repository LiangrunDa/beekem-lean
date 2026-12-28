module

public import Proofs.BeeKEMVariants.Common.Couple
public import Proofs.BeeKEMVariants.Common.UniformEntry

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Edge

open Finset Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

structure Context (P : Suite) (n : ℕ) (Ω σ : Type) where
  prepare : P.PK → Ω → σ
  message : σ → Bits n
  finish : P.PK → σ → P.PK → Bits n → ℝ

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
  {Ω σ : Type}

def parent (start : (P z).PK → Ω → σ)
    (done : (P z).PK → σ × Batch.Pair (P z) → (P z).PK → Bits (bits z) → ℝ) :
    Context (P z) (bits z) (Ω × Seed S z) (σ × Batch.Pair (P z)) where
  prepare p t := (start p t.1, KeyLaw.generate S z t.2)
  message s := S.e z s.2.2
  finish := done

def session (start : (P z).PK → Ω → σ)
    (done : (P z).PK → σ × Bits (bits z) → (P z).PK → Bits (bits z) → ℝ) :
    Context (P z) (bits z) (Ω × Bits (bits z)) (σ × Bits (bits z)) where
  prepare p t := (start p t.1, t.2)
  message := Prod.snd
  finish := done

variable (c : Context (P z) (bits z) Ω σ)

def observe (v : Input (P z)) (w : Ω) : ℝ :=
  let s := c.prepare v.recipient w
  c.finish v.recipient s v.focus (xor (c.message s) (S.key z v.tested))

def atState (real : Bool) (p : (P z).PK) (s : σ) : ℝ :=
  𝔼 x : Seed S z,
    let a := KeyLaw.generate S z x
    if real then
      c.finish p s a.1 (xor (c.message s) (S.key z ((P z).share p a.2)))
    else 𝔼 u, c.finish p s a.1 u

theorem xor_mean {n : ℕ} (m : Bits n) (f : Bits n → ℝ) :
    (𝔼 u, f (xor m u)) = 𝔼 u, f u :=
  Fintype.expect_equiv (⟨xor m, xor m, xor_cancel m, xor_cancel m⟩ : Equiv.Perm (Bits n))
    _ _ (fun _ ↦ rfl)

theorem at_fixed (real : Bool) (y : Seed S z) (w : Ω) :
    (𝔼 x, 𝔼 u, observe S z c (entry S z real x y u) w) =
      let p := (KeyLaw.generate S z y).1
      atState S z c real p (c.prepare p w) := by
  let score := fun v : (P z).PK × (P z).PK × Bits (bits z) ↦
    let s := c.prepare v.2.1 w
    c.finish v.2.1 s v.1 (xor (c.message s) v.2.2)
  refine expect_congr rfl fun x _ ↦ ?_
  refine (expect_congr rfl fun u _ ↦ congrArg score (entry_fields S z real x y u)).trans ?_
  cases real with
  | true => simp only [score, ↓reduceIte, Fintype.expect_const]
  | false =>
    let p := (KeyLaw.generate S z y).1
    let s := c.prepare p w
    simp only [score, Bool.false_eq_true, ↓reduceIte]
    exact xor_mean (c.message s) (c.finish p s (KeyLaw.generate S z x).1)

variable [Fintype Ω]

def test (v : Input (P z)) : ℝ := 𝔼 w, observe S z c v w

def experiment (real : Bool) : ℝ :=
  𝔼 y : Seed S z, 𝔼 w : Ω,
    let p := (KeyLaw.generate S z y).1
    atState S z c real p (c.prepare p w)

theorem experiment_eq (real : Bool) :
    experiment S z c real = rate S z real (test S z c) := by
  unfold experiment rate test
  simp only [← at_fixed]
  rw [expect_comm (f := fun x y ↦ 𝔼 u, 𝔼 w, observe S z c (entry S z real x y u) w)]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [expect_comm]
  exact expect_congr rfl fun x _ ↦ expect_comm _ _ _

theorem signed :
    experiment S z c true - experiment S z c false =
      rate S z true (test S z c) - rate S z false (test S z c) := by
  rw [experiment_eq, experiment_eq]

variable [∀ j, MeasurableSpace (P j).PK] [∀ j, MeasurableSpace (P j).SK]
    [∀ j, MeasurableSpace (P j).DK] [∀ j, MeasurableSpace (P j).Coins]
    [∀ j, Countable (P j).PK] [∀ j, MeasurableSingletonClass (P j).PK]
    [∀ j, MeasurableSingletonClass (P j).SK] [∀ j, MeasurableSingletonClass (P j).DK]

theorem signed_encoded (E : PPT.KeyEncoding P) (T : PPT.Word → PMF Bool)
    (ok : ∀ v, test S z c v = (T (E z v) true).toReal) :
    experiment S z c true - experiment S z c false =
      ((PPT.keyLaw S E true z).bind T true).toReal -
      ((PPT.keyLaw S E false z).bind T true).toReal := by
  rw [signed, encoded_accept, encoded_accept, funext ok]

end BeeKEMVariants.Dynamic.Edge
