module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonCurve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Programs

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Meter.Actor (originals tagged)
open scoped ENNReal

variable {P : Nat → Suite} {n m p r h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (n z+1))
    (S : ∀ z, Sources (P z) Unit) (watch : Nat → Watch)

def original (P : Nat → Suite) (n m p r : Nat → Nat) (watch : Nat → Watch) :
    Actors P (bits n) (All.count m) :=
  originals (Broadcast.Family.budget m p r) (plain P n m p r watch (fun _ ↦ id))

def exported (P : Nat → Suite) (n m p r : Nat → Nat) (watch : Nat → Watch) :
    Derived.Actors P (bits n) (All.count m) (Broadcast.Family.budget m p r) :=
  tagged (announced P n m p r watch (fun _ ↦ id))

theorem raw_ideal (m p r : Nat → Nat) (z k : Nat) :
    Plain.rate (q := Broadcast.Family.budget m p r z) (hh z) (K z) (e z) (S z)
      (original P n m p r watch z) k false = Machine.ideal (r z) k := by
  let q := Broadcast.Family.budget m p r z
  let D := generate (All.count m z) q (h z) (hh z) (K z) (e z)
  have room : Broadcast.capacity (All.guests (m z)).length (p z) (r z) + 1 ≤ q+1 := by
    rw [All.size]
  exact Machine.ideal_original (p z) (watch z) D k (r z) (All.distinct (m z)) room
    (draws (S z) _ _ _)

theorem raw_rate (m p r : Nat → Nat) :
    advantage (All.count m) (Broadcast.Family.budget m p r) h hh K e S (original P n m p r watch) =
      fun z k ↦ ENNReal.ofReal |Plain.rate (q := Broadcast.Family.budget m p r z) (hh z)
        (K z) (e z) (S z) (original P n m p r watch z) k true - Machine.ideal (r z) k| := by
  funext z k
  rw [← raw_ideal hh K e S watch m p r z k]
  rfl

variable (enc : ∀ z, (P z).DK → Bits (n z+1)) (decode : ∀ z, Bits (n z+1) → (P z).SK)

theorem flex_ideal (m p r : Nat → Nat) (z k : Nat) :
    Derived.rate (hh z) (K z) (e z) (enc z) (decode z) (S z)
      (exported P n m p r watch z) k false = Machine.ideal (r z) k := by
  let q := Broadcast.Family.budget m p r z
  let D := generate (All.count m z) q (h z) (hh z) (K z) (e z)
  have room : Broadcast.capacity (All.guests (m z)).length (p z) (r z) + 1 ≤ q+1 := by
    rw [All.size]
  exact Machine.ideal_probability (p z) (watch z) D (Derived.transform (enc z) (decode z)) k
    (r z) (All.distinct (m z)) room (draws (S z) _ _ _)

theorem flex_rate (m p r : Nat → Nat) :
    Derived.advantage (All.count m) (Broadcast.Family.budget m p r) h hh K e S
      (exported P n m p r watch) enc decode =
      fun z k ↦ ENNReal.ofReal |Derived.rate (hh z) (K z) (e z) (enc z) (decode z) (S z)
        (exported P n m p r watch z) k true - Machine.ideal (r z) k| := by
  funext z k
  rw [← flex_ideal hh K e S watch enc decode m p r z k]
  rfl

end Programs
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
