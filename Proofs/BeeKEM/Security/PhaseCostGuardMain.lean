module

public import Proofs.BeeKEM.Security.PhaseCostGuardRates
public import Proofs.BeeKEM.Security.PhaseCostByKeyMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret Wide Wide.Select
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)
open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open ByKey.Meter (RawPermit FlexPermit RawGames FlexGames RawGenerators FlexGenerators RawFast FlexFast)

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

variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat} {J : Cuts q N} {R : Schedules J}
    {both : Bool}
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound B) (pn : PolyBound N)
    (pb : PolyBound bits) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl pn pb fixed small room

theorem raw_main {U : ByKey.Original P bits m q h N B} {V : RawGenerators U}
    {W : RawPermit P bits m q h N B} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ}
    (G : RawGames h W (rawPolicy Y) both S len e) (base : Y.base e fill pad)
    (actor : RawAllowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V)
    (read : ByKey.Reads J (ByKey.lift U) (fun z _ ↦ originals q A z))
    (ok : ByKey.RareError J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
        (fun z _ ↦ originals q A z) ∨
      both = true ∧ ByKey.Low J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
        (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  rw [← raw_adv,← raw_reliable,← raw_excess,← original_eq]
  have guarded : ByKey.Reads J (ByKey.lift U) (fun z _ ↦ originals q (guardRaw A) z) := by
    rw [original_eq]
    exact key_reads read
  rcases ok with a | ⟨rfl,b⟩
  · refine ByKey.Meter.raw_rare v pm pq ph pl pn pb fixed small room G base
      (raw_allowed actor) admit load fast guarded ?_
    rw [original_eq]
    exact (show ByKey.RareError J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (tagged (q := q) (fun z _ ↦ originals q A z)) from by
        unfold ByKey.RareError
        rw [avg_error]
        exact a)
  · refine ByKey.Meter.raw_main v pm pq ph pl pn pb fixed small room G base
      (raw_allowed actor) admit load fast guarded ?_
    rw [original_eq]
    exact (show ByKey.Low J (ByKey.lift U) hh K e S (fun _ ↦ Data.unchanged)
      (tagged (q := q) (fun z _ ↦ originals q A z)) from by
        unfold ByKey.Low
        rw [avg_miss]
        exact b)

theorem flex_main {F : ByKey.Tagged P bits m q h N B} {Z : FlexGenerators F}
    {W : FlexPermit P bits m q h N B} {Y : FlexPolicy P bits m q σ}
    {A : DerivedCode P bits m q σ} (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W (flexPolicy Y) both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexAllowed Y A) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z)
    (read : ByKey.Reads J F (Actor.tagged A))
    (ok : ByKey.RareError J F hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A) ∨
      both = true ∧ ByKey.Low J F hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  rw [← flex_adv,← flex_reliable,← flex_excess,← tagged_eq]
  have guarded : ByKey.Reads J F (Actor.tagged (guardFlex A)) := by
    rw [tagged_eq]
    exact key_reads read
  rcases ok with a | ⟨rfl,b⟩
  · refine ByKey.Meter.flex_rare v pm pq ph pl pn pb fixed small room parse G base
      (flex_allowed actor) admit load fast guarded ?_
    rw [tagged_eq,ByKey.RareError,avg_error]
    exact a
  · refine ByKey.Meter.flex_main v pm pq ph pl pn pb fixed small room parse G base
      (flex_allowed actor) admit load fast guarded ?_
    rw [tagged_eq,ByKey.Low,avg_miss]
    exact b

end Proofs.BeeKEM.Security.Live.Phase.Guard
