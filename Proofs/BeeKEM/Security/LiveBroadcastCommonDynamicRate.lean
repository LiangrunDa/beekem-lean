module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Codes

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Meter.Actor (originals tagged)
open Programs (bits)
open scoped ENNReal

variable {P : Nat → Suite} {n m limit r h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m limit r
local notation "B" => bits n
local notation "σ" => States P n m limit

variable (sel : Initial P m limit) (tag : NamedTags P m limit r)
    (watch : Watches limit)
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (n z+1))
    (S : ∀ z, Sources (P z) Unit)

def original := originals Q (plain P n m limit r sel watch (fun _ ↦ id))
def exported := tagged (announced P n m limit r tag watch (fun _ ↦ id))

theorem raw_ideal (z k : Nat) :
    Plain.rate (q := Q z) (hh z) (K z) (e z) (S z)
      (original (n := n) (r := r) sel watch z) k false = Machine.ideal (r z) k := by
  let D := generate (M z) (Q z) (h z) (hh z) (K z) (e z)
  have room : Broadcast.capacity (All.guests (m z)).length (limit z) (r z) + 1 ≤ Q z + 1 := by
    rw [All.size]
  rw [Plain.rate, ← Data.original]
  exact Picker.dependent_ideal (fun _ ↦ sel z) (watch z) D Data.unchanged k (r z)
    (All.distinct (m z)) room (draws (S z) _ _ _)

theorem raw_rate :
    advantage M Q h hh K e S (original (r := r) sel watch) =
      fun z k ↦ ENNReal.ofReal |Plain.rate (q := Q z) (hh z) (K z) (e z)
        (S z) (original (r := r) sel watch z) k true - Machine.ideal (r z) k| := by
  funext z k
  rw [← raw_ideal (r := r) sel watch hh K e S z k]
  rfl

variable (enc : ∀ z, (P z).DK → Bits (n z+1)) (decode : ∀ z, Bits (n z+1) → (P z).SK)

theorem flex_ideal (z k : Nat) :
    Derived.rate (hh z) (K z) (e z) (enc z) (decode z) (S z)
      (exported tag watch z) k false = Machine.ideal (r z) k := by
  let D := generate (M z) (Q z) (h z) (hh z) (K z) (e z)
  have room : Broadcast.capacity (All.guests (m z)).length (limit z) (r z) + 1 ≤ Q z + 1 := by
    rw [All.size]
  exact Picker.dependent_ideal (fun x ↦ tag z (Derived.tags x)) (watch z) D
    (Derived.transform (enc z) (decode z)) k (r z) (All.distinct (m z)) room (draws (S z) _ _ _)

theorem flex_rate :
    Derived.advantage M Q h hh K e S (exported tag watch) enc decode =
      fun z k ↦ ENNReal.ofReal |Derived.rate (hh z) (K z) (e z) (enc z) (decode z) (S z)
        (exported tag watch z) k true - Machine.ideal (r z) k| := by
  funext z k
  rw [← flex_ideal tag watch hh K e S enc decode z k]
  rfl

end Codes
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
