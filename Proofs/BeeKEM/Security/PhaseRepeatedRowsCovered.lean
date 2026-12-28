module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsSchedule
public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {P : Nat → Suite} {n m q l r d h : Nat → Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (S : ∀ z, Sources (P z) Unit)

theorem sufficient (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (positive n z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (positive n z))
    (A : Derived.Actors P (positive n) m q)
    (shape : ∀ z tags, Realized (l z) (A z tags)) :
    (protocol m q l).Covered hh K e S f A :=
  fun z k _ ↦ ae_of_all _ fun x y ↦ full hh K e f A shape z k (fun _ ↦ false) x y

theorem raw_covered (l r d : Nat → Nat) :
    (fixed l r d).Covered (Series.depth l r d) K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ Series.family P n l r d z) :=
  sufficient _ _ _ _ _ _ fun _ _ ↦ All.shape _ _

theorem flex_covered (l r d : Nat → Nat) (enc : ∀ z, (P z).DK → Bits (positive n z))
    (decode : ∀ z, Bits (positive n z) → (P z).SK) :
    (fixed l r d).Covered (Series.depth l r d) K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (Series.tagged P n l r d) :=
  sufficient _ _ _ _ _ _ fun _ _ ↦ All.shape _ _

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
