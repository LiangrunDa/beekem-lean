module

public import Proofs.BeeKEM.Security.PinsLimit
public import Proofs.BeeKEM.Security.LotteryRemaining

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

def choices (m q d : Nat → Nat) :
    Strategies m q (pool m q d) (fun z ↦ copies (m z) (q z)) :=
  fun z k ↦ guess (m z) (q z) (d z) k

variable {d : Nat → Nat}

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Few (d : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, Small (hh z) (K z) (e z) (f z) (S z) (A z) k (d z) b

theorem few_of_places (old : Cover.Few hh K e S f A d) : Few hh K e S f A d :=
  fun z k pos b ↦ small_of_places _ _ _ _ _ _ _ b (old z k pos b)

theorem few (limit : ∀ z a, Game.QueryBound (A z a) (q z+1)) :
    Few hh K e S f A (Cover.need q) :=
  fun z k _ b ↦ small _ _ _ _ _ _ k (limit z) b

variable {hh K e S f A} (ok : Few hh K e S f A d)

include ok

theorem remaining_eq (z k : Nat) (pos : 1 ≤ k) :
    Residual.gap (rules (choices m q d) z k) (hh z) (K z) (e z) (f z) (S z) (A z) k =
      remaining hh K e S f A z k :=
  gap_eq _ _ _ _ _ _ _ (ok z k pos)

theorem small_iff :
    UniformSmall (Residual.magnitude (fun z k ↦
      Residual.gap (rules (choices m q d) z k) (hh z) (K z) (e z) (f z) (S z) (A z) k)) ↔
    UniformSmall (Residual.magnitude (remaining hh K e S f A)) := by
  constructor
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, remaining_eq ok z k pos, le_refl]
  · intro bound
    refine bound.mono fun z k pos ↦ ?_
    simp only [Residual.magnitude, remaining_eq ok z k pos, le_refl]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins
