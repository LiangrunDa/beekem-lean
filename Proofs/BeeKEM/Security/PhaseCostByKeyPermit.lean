module

public import Proofs.BeeKEM.Security.PhaseCostByKeyFamily
public import Proofs.BeeKEM.Security.CommonCostTests
public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open Grouped.Meter (Schedules Timely)

open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Compile (OriginalTests DerivedTests)
open Batch.Path

abbrev RawPermit (P : Nat → Suite) (bits m q h N B : Nat → Nat) :=
  ∀ J : Cuts q N, Schedules J → ∀ U : ByKey.Original P bits m q h N B, RawGenerators U → Prop

abbrev FlexPermit (P : Nat → Suite) (bits m q h N B : Nat → Nat) :=
  ∀ J : Cuts q N, Schedules J → ∀ F : ByKey.Tagged P bits m q h N B, FlexGenerators F → Prop

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B : Nat → Nat}
    {J : Cuts q N} {R : Schedules J} {both : Bool}
    {U : ByKey.Original P bits m q h N B} {V : RawGenerators U}
    {F : ByKey.Tagged P bits m q h N B} {Z : FlexGenerators F}

inductive RawCert (W : RawPermit P bits m q h N B) (Y : RawPolicy P bits m σ) (both : Bool) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N B z * Wide.budget q z) where
  | run {J : Cuts q N} (R : Schedules J) {U : ByKey.Original P bits m q h N B} (V : RawGenerators U)
      (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
      (coverage : Bool) (allow : coverage = true → both = true)
      (admit : W J R U V) (load : Timely R) (cheap : RawFast V)
      (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert W Y both (rawTests J U hh e fill pad (originals q A) coverage)
        (rawDevices R V hh e fill pad A coverage)

inductive FlexCert (W : FlexPermit P bits m q h N B) (Y : FlexPolicy P bits m q σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (both : Bool) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N B z * Wide.budget q z) where
  | run {J : Cuts q N} (R : Schedules J) {F : ByKey.Tagged P bits m q h N B} (Z : FlexGenerators F)
      (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (T : DerivedCode P bits m q σ)
      (coverage : Bool) (allow : coverage = true → both = true)
      (admit : W J R F Z) (load : Timely R) (cheap : FlexFast Z)
      (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y T) :
      FlexCert W Y e both (flexTests J F hh e enc fill pad (Actor.tagged T) coverage)
        (flexDevices R Z hh e enc fill pad T coverage)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (h : Nat → Nat) (W : RawPermit P bits m q h N B)
    (Y : RawPolicy P bits m σ) (both : Bool) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (RawCert (h := h) W Y both) Y.unit e

abbrev FlexGames (h : Nat → Nat) (W : FlexPermit P bits m q h N B)
    (Y : FlexPolicy P bits m q σ) (both : Bool) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (FlexCert (h := h) W Y e both) Y.unit enc

variable (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pN : Short N) (pB : PolyBound B)

section Original

variable {W : RawPermit P bits m q h N B} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ}

def rawGames (G : RawGames h W Y both S len e) :
    OriginalGames m q h (width bits q N B) S e where
  len := len
  fastH := OriginalTests.Key (RawCert W Y both) Y.unit
  fastE := OriginalTests.Cipher (RawCert W Y both) Y.unit
  fastO := OriginalTests.Output (RawCert W Y both) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

include pn pm pq ph pN pB

theorem raw_permits (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V)
    (coverage : Bool) (allow : coverage = true → both = true) :
    (rawGames G).Runs (rawTests J U hh e fill pad (originals q A) coverage) := by
  have cert := RawCert.run (W := W) (Y := Y) R V hh e fill pad A coverage allow
    admit load fast base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨v,pv,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  obtain ⟨a,c,o⟩ := OriginalTests.permits (Phase.Meter.slots_short pn pq pN pB.clog_two)
    ph (sizes_poly pm pq ph) (total_poly coverage pn pm pq ph pN pB pb pu pv)
    Y.poly cert (raw_bounded R V hh e fill pad A coverage table cheap active)
  exact ⟨a,c,o⟩

theorem raw_runs (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V) :
    (rawGames G).Runs (rawTests J U hh e fill pad (originals q A) false) :=
  raw_permits pn pm pq ph pN pB G base actor admit load fast false (by simp)

theorem raw_accepts (G : RawGames h W Y true S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J R U V) (load : Timely R) (fast : RawFast V) :
    (rawGames G).Accepts (rawTests J U hh e fill pad (originals q A)) :=
  let ok := fun c ↦ raw_permits (hh := hh) pn pm pq ph pN pB G base actor admit load fast c
    (fun _ ↦ rfl)
  ⟨fun c ↦ (ok c).keys,fun c ↦ (ok c).cipher,fun c ↦ (ok c).root⟩

end Original

section DerivedOutput

variable {W : FlexPermit P bits m q h N B} {Y : FlexPolicy P bits m q σ}
    {T : DerivedCode P bits m q σ}

def flexGames (G : FlexGames h W Y both S len e enc) :
    DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (FlexCert W Y e both) Y.unit
  fastE := DerivedTests.Cipher (FlexCert W Y e both) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

include pn pm pq ph pN pB

theorem flex_permits (G : FlexGames h W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z)
    (coverage : Bool) (allow : coverage = true → both = true) :
    (flexGames G).Runs (flexTests J F hh e enc fill pad (Actor.tagged T) coverage) := by
  have cert := FlexCert.run (W := W) (Y := Y) (e := e) R Z hh enc fill pad T coverage allow
    admit load fast base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨v,pv,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  obtain ⟨a,c⟩ := DerivedTests.permits (Phase.Meter.slots_short pn pq pN pB.clog_two)
    ph (sizes_poly pm pq ph) (total_poly coverage pn pm pq ph pN pB pb pu pv)
    Y.poly cert (flex_bounded R Z hh e enc fill pad T coverage table cheap active)
  exact ⟨a,c⟩

theorem flex_runs (G : FlexGames h W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z) :
    (flexGames G).Runs (flexTests J F hh e enc fill pad (Actor.tagged T) false) :=
  flex_permits pn pm pq ph pN pB G base actor admit load fast false (by simp)

theorem flex_accepts (G : FlexGames h W Y true S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (admit : W J R F Z) (load : Timely R) (fast : FlexFast Z) :
    (flexGames G).Accepts (flexTests J F hh e enc fill pad (Actor.tagged T)) :=
  let ok := fun c ↦ flex_permits (hh := hh) pn pm pq ph pN pB G base actor admit load fast c
    (fun _ ↦ rfl)
  ⟨fun c ↦ (ok c).keys,fun c ↦ (ok c).cipher⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
