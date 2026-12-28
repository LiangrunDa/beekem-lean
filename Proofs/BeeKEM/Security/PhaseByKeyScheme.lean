module

public import Proofs.BeeKEM.Security.CommonKeyedOriginal
public import Proofs.BeeKEM.Security.CommonKeyedDerived
public import Proofs.BeeKEM.Security.PhaseScheme

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Pack.Keyed (Policy)

abbrev Original (P : Nat → Suite) (bits m q h N B : Nat → Nat) :=
  ∀ z, Nat → Seed (bits z) (N z) (q z+1) → Policy (P z) (m z) (q z) (h z) (B z)

abbrev Tagged (P : Nat → Suite) (bits m q h N B : Nat → Nat) :=
  ∀ z, Nat → Seed (bits z) (N z) (q z+1) → Policy.Family (P z) (m z) (q z) (h z) (B z)

def lift (U : Original P bits m q h N B) : Tagged P bits m q h N B :=
  fun z k d _ ↦ U z k d

variable (J : Cuts q N)

def rawTests (U : Original P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (coverage : Bool) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ Phase.width bits q N B z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    (U z k d).original (hh z) (fill z) k (pad z) (e z) (stage (J z) k d (A z)) coverage

def flexTests (U : Tagged P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Derived.Actors P bits m q) (coverage : Bool) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ Phase.width bits q N B z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    Policy.exported (U z k d) (hh z) (fill z) k (pad z) (e z) (enc z)
      (fun t ↦ stage (J z) k d (A z t)) coverage

def Reads (U : Tagged P bits m q h N B) (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d t,
    Public.Reads (fun a c ↦ (U z k d t).use a c = true) (stage (J z) k d (A z t))

end Proofs.BeeKEM.Security.Live.Phase.ByKey
