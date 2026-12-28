module

public import Proofs.BeeKEM.Security.LotterySharingLimit
public import Proofs.BeeKEM.Security.LotteryRemaining

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev Tables (m q L : Nat → Nat) := ∀ z, Nat → Profiles (m z) (q z) (L z)

def choices (F : Tables m q L) (d : Nat → Nat) :
    Strategies m q (fun z ↦ L z * pool m q d z) (fun z ↦ copies (m z) (q z)) :=
  fun z k ↦ design (F z k) (d z) k

variable {d : Nat → Nat} (F : Tables m q L)

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Supported (d : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, Fits (F z k) (d z) (hh z) (K z) (e z) (f z) (S z) (A z) k b

variable {F hh K e S f A} (ok : Supported F hh K e S f A d)

include ok

theorem remaining_eq (z k : Nat) (pos : 1 ≤ k) :
    Residual.gap (rules (choices F d) z k) (hh z) (K z) (e z) (f z) (S z) (A z) k =
      remaining hh K e S f A z k :=
  gap_eq _ _ _ _ _ _ _ _ _ (ok z k pos)

theorem small_iff :
    UniformSmall (Residual.magnitude (fun z k ↦
      Residual.gap (rules (choices F d) z k) (hh z) (K z) (e z) (f z) (S z) (A z) k)) ↔
    UniformSmall (Residual.magnitude (remaining hh K e S f A)) := by
  constructor
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, remaining_eq ok z k pos, le_refl]
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, remaining_eq ok z k pos, le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
