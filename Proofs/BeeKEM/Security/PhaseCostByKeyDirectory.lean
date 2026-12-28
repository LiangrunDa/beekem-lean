module

public import Proofs.BeeKEM.Security.PhaseCostByKeyMain
public import Proofs.BeeKEM.Security.PhaseCostByKeyFallback
public import Proofs.BeeKEM.Security.CommonPackCostKeyedReuse
public import Proofs.BeeKEM.Security.PhaseCostGroupedPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter.Fallback

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Meter (Actor)
open Phase.Auto (Cuts Budget)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)

open Pack.Keyed.Meter

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B s : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

inductive PlainSource (P : Nat → Suite) (C : Plain m q h B s)
    (W : Grouped.Meter.Permit bits m q N B) :
    RawPermit P bits m q h N (doubled B) where
  | attach {J : Cuts q N} (R : Schedules J) {U : Grouped.Scheme bits m q N B}
      (V : Grouped.Meter.Generators U) (size : PolyBound s) (allow : W J R U V) :
      PlainSource P C W J R (raw P C U) (original P C V)

inductive TaggedSource (P : Nat → Suite) (T : Tags m q h B s)
    (W : Grouped.Meter.Permit bits m q N B) :
    FlexPermit P bits m q h N (doubled B) where
  | attach {J : Cuts q N} (R : Schedules J) {U : Grouped.Scheme bits m q N B}
      (V : Grouped.Meter.Generators U) (size : PolyBound s) (allow : W J R U V) :
      TaggedSource P T W J R (flex P T U) (exported P T V)

def byUser (q B : Nat → Nat) (l : ∀ z, Fin (h z)) (a : ∀ z, User (m z)) :
    Plain m q h B (fun _ ↦ 3) :=
  fun z ↦ Reuse.original (q z) (B z) (l z) (a z)

def byLabel (m q B : Nat → Nat) (l : ∀ z, Fin (h z)) :
    Tags m q h B (fun _ ↦ 3) :=
  fun z ↦ Reuse.exported (m z) (q z) (B z) (l z)

variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat} {J : Cuts q N} {R : Schedules J}
    {both : Bool} {W : Grouped.Meter.Permit bits m q N B}
    {U : Grouped.Scheme bits m q N B} {V : Grouped.Meter.Generators U}
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound B) (pn : PolyBound N)
    (pb : PolyBound bits) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl pn pb fixed small room

theorem raw_main {C : Plain m q h B s} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ} (ps : PolyBound s)
    (G : RawGames h (PlainSource P C W) Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R)
    (fast : Grouped.Meter.Fast V)
    (reads : Grouped.Reads J U (fun z _ ↦ originals q A z))
    (ok : Grouped.RareError J U hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) ∨
      both = true ∧ Grouped.Low J U hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  have source := PlainSource.attach (P := P) (C := C) R V ps admit
  have cheap := raw_fast P C V ps fast
  rcases ok with rare | ⟨rfl,low⟩
  · exact Meter.raw_rare v pm pq ph (doubled_poly pl) pn pb fixed small room G base actor
      source load cheap (raw_reads C reads) (raw_rare_error C rare)
  · exact Meter.raw_main v pm pq ph (doubled_poly pl) pn pb fixed small room G base actor
      source load cheap (raw_reads C reads) (raw_low C low)

theorem flex_main {T : Tags m q h B s} {Y : FlexPolicy P bits m q σ}
    {A : DerivedCode P bits m q σ} (ps : PolyBound s)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h (TaggedSource P T W) Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : W J R U V) (load : Timely R)
    (fast : Grouped.Meter.Fast V)
    (reads : Grouped.Reads J U (Actor.tagged A))
    (ok : Grouped.RareError J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A) ∨
      both = true ∧ Grouped.Low J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  have source := TaggedSource.attach (P := P) (T := T) R V ps admit
  have cheap := flex_fast P T V ps fast
  rcases ok with rare | ⟨rfl,low⟩
  · exact Meter.flex_rare v pm pq ph (doubled_poly pl) pn pb fixed small room parse G base actor
      source load cheap (flex_reads T reads) (flex_rare_error T rare)
  · exact Meter.flex_main v pm pq ph (doubled_poly pl) pn pb fixed small room parse G base actor
      source load cheap (flex_reads T reads) (flex_low T low)

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter.Fallback
