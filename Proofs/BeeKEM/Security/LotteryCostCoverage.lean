module

public import Proofs.BeeKEM.Security.LotteryCostEvidence
public import Proofs.BeeKEM.Security.PlainScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret Batch.Path
open Meter.Actor (originals tagged)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {σ : Nat → Type}

def RawClass (X : RawPolicy P bits m σ) (q : Nat → Nat) (A : Actors P bits m) : Prop :=
  ∃ C, RawPolicy.Allowed X q C ∧ originals q C = A

def FlexClass (X : FlexPolicy P bits m q σ) (A : Derived.Actors P bits m q) : Prop :=
  ∃ C, FlexPolicy.Allowed X C ∧ tagged C = A

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Clear : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ b) (x,y))
    Game.Accept k true t → clear (q z) k t = true

noncomputable def mass (b : Bool) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Residual.missed (clear (q z) k) (hh z) (K z) (e z) (f z) (S z) (A z) k b)

def Rare : Prop := ∀ b, UniformSmall (mass hh K e S f A b)

def SmallResidue : Prop := UniformSmall (Residual.magnitude (remaining hh K e S f A))

variable {hh K e S f A}

theorem Clear.zero (ok : Clear hh K e S f A) (b : Bool) (z k : Nat) (pos : 1 ≤ k) :
    mass hh K e S f A b z k = 0 := by
  rw [mass, Residual.missed_eq_zero _ _ _ _ _ _ _ _ b (ok z k pos b), ENNReal.ofReal_zero]

theorem Clear.rare (ok : Clear hh K e S f A) : Rare hh K e S f A :=
  fun b ↦ ⟨_, Negligible.zero, fun z k pos ↦ (ok.zero b z k pos).le⟩

theorem Rare.small (ok : Rare hh K e S f A) : SmallResidue hh K e S f A := by
  refine ((ok true).add (ok false)).mono fun z k _ ↦ ?_
  unfold Residual.magnitude remaining mass
  apply (ENNReal.ofReal_le_ofReal (Residual.gap_le _ _ _ _ _ _ _ _)).trans
  rcases le_total (Residual.missed (clear (q z) k) (hh z) (K z) (e z) (f z) (S z) (A z) k true)
    (Residual.missed (clear (q z) k) (hh z) (K z) (e z) (f z) (S z) (A z) k false) with le | le
  · rw [max_eq_right le]
    exact le_add_self
  · rw [max_eq_left le]
    exact le_self_add

theorem Clear.small (ok : Clear hh K e S f A) : SmallResidue hh K e S f A :=
  ok.rare.small

theorem Ready.small_iff [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {B : Backends P bits m q h} (ctrl : Ready B hh K e f)
    (S : ∀ z, Sources (P z) Unit) (C : Meter.Actor.DerivedCode P bits m q σ) :
    UniformSmall (Residual.magnitude (measured S C B)) ↔ SmallResidue hh K e S f (tagged C) := by
  rw [ctrl.measured_eq S C]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
