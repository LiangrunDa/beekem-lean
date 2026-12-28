module

public import Proofs.BeeKEM.Security.LotteryCostRetryConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L M B u a r w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Close magnitude)

variable (C : Meter.Menus m q w) (pos : ∀ z, 0 < a z)

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def UsuallyDense (a : Nat → Nat) : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal (margin (C z k) k
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun x ↦ A z (Derived.tags x)) (draws (S z) (m z) (q z) (h z)) (a z)))

variable {C hh K e S f A}

theorem UsuallyDense.of_frequent (ok : Frequent C hh K e S f A a) :
    UsuallyDense C hh K e S f A a := by
  refine ⟨_, Negligible.zero, fun z k pos ↦ ?_⟩
  simp only [margin_zero _ _ _ _ _ _ (ok z k pos), ENNReal.ofReal_zero, le_refl]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem close_of_density (pq : PolyBound q) (good : UsuallyDense C hh K e S f A a) :
    Close (part (drawsFor C pos) hh K e S f A) (remaining hh K e S f A) := by
  refine (UniformSmall.add good (small_delta pq)).mono fun z k _ ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (compare_rare (C z k) k
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun x ↦ A z (Derived.tags x)) (draws (S z) (m z) (q z) (h z))
    (pos z) (Nat.succ_pos z))).trans ENNReal.ofReal_add_le

theorem small_iff (pq : PolyBound q) (good : UsuallyDense C hh K e S f A a) :
    UniformSmall (magnitude (part (drawsFor C pos) hh K e S f A)) ↔
    UniformSmall (magnitude (remaining hh K e S f A)) :=
  (close_of_density pos pq good).iff_small

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
