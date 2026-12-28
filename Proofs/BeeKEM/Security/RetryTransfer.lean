module

public import Proofs.BeeKEM.Security.RetryOneKey
public import Proofs.BeeKEM.Security.RetryDecay
public import Proofs.BeeKEM.Security.LotteryRemaining

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B u a r w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Close magnitude)

def length (a : Nat → Nat) (z : Nat) := a z * (z+1)
def space (w a : Nat → Nat) (z : Nat) := w z ^ length a z

theorem length_poly (pa : PolyBound a) : PolyBound (length a) :=
  let lin : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  pa.mul (lin.add (PolyBound.const 1))

variable (C : Meter.Menus m q w) (pos : ∀ z, 0 < a z)

theorem space_pos (a : Nat → Nat) (C : Meter.Menus m q w) (z : Nat) : 0 < space w a z :=
  total (C z 0) (length a z)

def drawsFor : Strategies m q (space w a) (length a) :=
  fun z k ↦ table (C z k) (Nat.mul_pos (pos z) (Nat.succ_pos z))

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Frequent (a : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → Abundant (C z k) k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (fun x ↦ A z (Derived.tags x)) (draws (S z) (m z) (q z) (h z)) (a z)

variable {C hh K e S f A} (pq : PolyBound q) (high : Frequent C hh K e S f A a)

include pq high

theorem close :
    Close (part (drawsFor C pos) hh K e S f A) (remaining hh K e S f A) := by
  refine (small_delta pq).mono fun z k hk ↦ ?_
  apply ENNReal.ofReal_le_ofReal
  exact compare (C z k) k _ _ _ _ (pos z) (Nat.succ_pos z) (high z k hk)

theorem small_iff :
    UniformSmall (magnitude (part (drawsFor C pos) hh K e S f A)) ↔
    UniformSmall (magnitude (remaining hh K e S f A)) :=
  (close pos pq high).iff_small

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
