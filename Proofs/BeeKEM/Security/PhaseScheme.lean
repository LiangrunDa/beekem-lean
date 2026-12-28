module

public import Proofs.BeeKEM.Security.PhaseAutoPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

structure Scheme (P : Nat → Suite) (X I : Nat → Type) (bits m q N L : Nat → Nat) where
  menu : ∀ z : Nat, Nat → Seed (bits z) (N z) (q z+1) → X z → Common.Menu (m z) (q z) (L z)
  initial : ∀ z : Nat, Nat → Seed (bits z) (N z) (q z+1) → I z → User (m z) → Bool
  look : ∀ z : Nat, Nat → Seed (bits z) (N z) (q z+1) → I z →
    Observer (P z) (bits z) (m z) (X z)

abbrev Basic (P : Nat → Suite) (X : Nat → Type) :=
  Scheme P X (fun _ ↦ Unit)

abbrev Tagged (P : Nat → Suite) (X : Nat → Type) (bits m q : Nat → Nat) :=
  Scheme P X (fun z ↦ Tags (P z) (q z)) bits m q

def lift (U : Basic P X bits m q N L) : Tagged P X bits m q N L where
  menu := U.menu
  initial z k d _ := U.initial z k d ()
  look z k d _ := U.look z k d ()

abbrev Cuts (q N : Nat → Nat) := ∀ z, Partition (q z+1) (N z)

variable (J : Cuts q N)

def rawTests (U : Basic P X bits m q N L) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (coverage : Bool) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    raw (U.menu z k d) k (U.initial z k d ()) (U.look z k d ()) (hh z)
      (e z) (fill z) (pad z) (stage (J z) k d (A z)) coverage

def flexTests (U : Tagged P X bits m q N L) (hh : ∀ z, 0 < h z)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Derived.Actors P bits m q) (coverage : Bool) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z) :=
  fun z k ↦ collect fun d : Seed (bits z) (N z) (q z+1) ↦
    flex (U.menu z k d) k (U.initial z k d) (U.look z k d) (hh z)
      (enc z) (fill z) (pad z) (fun t ↦ stage (J z) k d (A z t)) coverage

end Proofs.BeeKEM.Security.Live.Phase.Auto
