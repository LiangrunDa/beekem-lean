module

public import Proofs.BeeKEM.PPT.Frontier.Balance
public import Proofs.BeeKEM.Security.PhasePrivateSingleReduce

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

abbrev focusWidth (bits q r : Nat → Nat) := Extra.width r (Single.coins bits q)

theorem focusWidth_time (sz : Sizes S m q r) :
    ComputableInPolyTime (focusWidth bits q r) encUnary encUnary := by
  have n := unary_add' sz.queries (.const 1)
  exact unary_add' sz.privateBits (unary_add' ((unary_clog_const 2).comp n)
    (unary_mul' sz.secret n))

def focusInputs (p : Inputs S W m q r) : Inputs S W m q (focusWidth bits q r) :=
  ⟨{ p.size with privateBits := focusWidth_time p.size }, p.program, p.good, p.coin⟩

def focusBoxes (b : Boxes p) : Boxes (focusInputs p) := ⟨b.encrypt,b.time,b.ok⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem focus_raw (q : Nat → Nat) (D : Phase.Private.Original P bits m σ r)
    (z k : Nat) :
    rawKI S hh D q z k = (half (q z) : ℝ≥0∞) *
      rawKI S hh (Single.raw q D (clipped q z k)) q z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Single.raw_ki]
  unfold rawKI rawActor actor Phase.Private.read
  rw [Single.raw_cap]

theorem focus_flex (T : Tagged P bits m q σ r) (z k : Nat) :
    flexKI S hh T z k = (half (q z) : ℝ≥0∞) *
      flexKI S hh (Single.flex T (clipped q z k)) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Single.flex_ki]
  unfold flexKI flexActor actor Phase.Private.read
  rw [Single.flex_cap]

theorem scale_close {a g : Residual.Amount} {n : Nat → Nat} (pn : PolyBound n)
    (close : Residual.Close a g) :
    Residual.Close (fun z k ↦ (n z : ℝ) * a z k) (fun z k ↦ (n z : ℝ) * g z k) := by
  refine (UniformSmall.mul_poly close pn).mono ?_
  intro z k _
  simp only [magnitude, ← mul_sub, abs_mul, Nat.abs_cast, ENNReal.ofReal_mul (Nat.cast_nonneg (n z)),
    ENNReal.ofReal_natCast, le_rfl]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
