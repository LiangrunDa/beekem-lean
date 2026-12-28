module

public import Proofs.BeeKEM.Security.CommonRouteCensusConcrete
public import Proofs.BeeKEM.Security.CommonMassFamily
public import Proofs.BeeKEM.Security.CommonRouteOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount magnitude Rules)
open Lottery (small_add)

section Series

variable (R : Routes P X m q h) (J : Meter.Designs X m q L M) (p : Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def risk : Amount :=
  fun z k ↦ penalty (R z k) (J z k) (p z k)
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (S z)

noncomputable def delta : Amount :=
  fun z k ↦ diff (hit (R z k) (J z k) (p z k)
    (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (S z))

def Approved : Prop := ∀ z k, 1 ≤ k →
  Uniform (R z k) (J z k) ∧ Audit (R z k) (J z k) (p z k) (S z) (A z)

def rawPlans (pick : Meter.Originals P X m q h L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Actors P bits m) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine
    (rawSet (J z k) (p z k) (pick z k) (hh z) (e z) (fill z) (A z) (pad z))

def flexPlans (pick : Meter.Tagged P X m q h L)
    (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Derived.Actors P bits m q) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine
    (flexSet (J z k) (p z k) (pick z k) (hh z) (enc z) (fill z) (A z) (pad z))

end Series

variable [∀ z, Countable (X z)]
    {R : Routes P X m q h} {J : Meter.Designs X m q L M}
    {p : Rules m} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_part {A : Actors P bits m} {pick : Meter.Originals P X m q h L}
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Approved R J p S (fun z _ ↦ A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, RawMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (rare : UniformSmall (magnitude (risk R J p hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))))
    (tests : Direct.Small (rawPlans J p pick hh e fill pad A) (Plain.inputs m q h S bits)) :
    UniformSmall (magnitude (residual R J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))) := by
  refine Mass.controlled (d := delta R J p hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) pq ph pb
    (small_add (small_add tests.keys tests.cipher) tests.final) rare ?_ ?_
  · intro z k hk
    exact transfer _ _ _ _ _ _ _ (ok z k hk).2.permits
  · intro z k hk
    exact original (fill z) (pad z) (v z) (room z) (positive z) (size z)
      (tests.independent z) (ok z k hk).1 (limit z)
      (ok z k hk).2 (choose z k hk)

theorem flex_part {A : Derived.Actors P bits m q} {pick : Meter.Tagged P X m q h L}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Approved R J p S A)
    (choose : ∀ z k, 1 ≤ k → ∀ r, FlexMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (rare : UniformSmall (magnitude (risk R J p hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)))
    (tests : Flex.Small (flexPlans J p pick hh enc fill pad A) (Plain.inputs m q h S bits)) :
    UniformSmall (magnitude (residual R J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)) := by
  refine Mass.controlled (d := delta R J p hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) pq ph pb
    (small_add tests.keys tests.cipher) rare ?_ ?_
  · intro z k hk
    exact transfer _ _ _ _ _ _ _ (ok z k hk).2.permits
  · intro z k hk
    exact exported (fill z) (pad z) (v z) (room z) (positive z) (size z)
      (tests.independent z) (ok z k hk).1 (parse z) (uniformKey z) (limit z)
      (ok z k hk).2 (choose z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
