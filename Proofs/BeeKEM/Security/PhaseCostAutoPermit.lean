module

public import Proofs.BeeKEM.Security.PhaseCostAutoFamily
public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Kit)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Meter (Schedule work work_poly rawCollect flexCollect rawCollect_steps flexCollect_steps)
open Lottery (Short RawPolicy FlexPolicy)
open Compile (OriginalTests DerivedTests)
open Batch.Path
open Cost (Tick)

abbrev RawPermit (P : Nat → Suite) (bits m q N L : Nat → Nat) :=
  ∀ X (J : Cuts q N), Schedules J → PlainKit P X bits m q N L → Prop

abbrev FlexPermit (P : Nat → Suite) (bits m q N L : Nat → Nat) :=
  ∀ X (J : Cuts q N), Schedules J → TaggedKit P X bits m q N L → Prop

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h N L : Nat → Nat}
    {J : Cuts q N} {R : Schedules J} {both : Bool}

inductive RawCert (W : RawPermit P bits m q N L) (Y : RawPolicy P bits m σ) (both : Bool) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z) where
  | run {X : Nat → Type} {J : Cuts q N} (R : Schedules J)
      (U : PlainKit P X bits m q N L)
      (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
      (coverage : Bool) (allow : coverage = true → both = true)
      (admit : W X J R U) (load : Timely R) (cheap : Fast U)
      (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert W Y both (rawTests J (scheme U) hh e fill pad (originals q A) coverage)
        (rawDevices R U hh e fill pad A coverage)

inductive FlexCert (W : FlexPermit P bits m q N L) (Y : FlexPolicy P bits m q σ) (both : Bool) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ width bits q N L z * Wide.budget q z) where
  | run {X : Nat → Type} {J : Cuts q N} (R : Schedules J)
      (V : TaggedKit P X bits m q N L)
      (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (B : DerivedCode P bits m q σ)
      (coverage : Bool) (allow : coverage = true → both = true)
      (admit : W X J R V) (load : Timely R) (cheap : Fast V)
      (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y B) :
      FlexCert W Y both (flexTests J (scheme V) hh enc fill pad (Actor.tagged B) coverage)
        (flexDevices R V hh enc fill pad B coverage)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (h : Nat → Nat) (W : RawPermit P bits m q N L)
    (Y : RawPolicy P bits m σ) (both : Bool) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (RawCert (h := h) W Y both) Y.unit e

abbrev FlexGames (h : Nat → Nat) (W : FlexPermit P bits m q N L)
    (Y : FlexPolicy P bits m q σ) (both : Bool) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (FlexCert (h := h) W Y both) Y.unit enc

variable (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pN : Short N) (pl : PolyBound L)

section Original

variable {W : RawPermit P bits m q N L} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ} {U : PlainKit P X bits m q N L}

def rawGames (G : RawGames h W Y both S len e) :
    Prefix.Auto.OriginalGames m q h (width bits q N L) S e where
  len := len
  fastH := OriginalTests.Key (RawCert W Y both) Y.unit
  fastE := OriginalTests.Cipher (RawCert W Y both) Y.unit
  fastO := OriginalTests.Output (RawCert W Y both) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

include pn pm pq ph pN pl

theorem raw_permits (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W X J R U) (load : Timely R) (fast : Fast U)
    (coverage : Bool) (allow : coverage = true → both = true) :
    (rawGames G).Runs (rawTests J (scheme U) hh e fill pad (originals q A) coverage) := by
  have cert := RawCert.run (W := W) (Y := Y) R U hh e fill pad A coverage allow
    admit load fast base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨v,pv,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  have pr := Kit.cost_poly pm pq ph pl (work_poly pq pu) pv
  obtain ⟨a,c,o⟩ := OriginalTests.permits (Phase.Meter.slots_short pn pq pN pl.clog_two)
    ph (sizes_poly pm pq ph) (total_poly coverage pn pm pq ph pN pl pb pr pu pv)
    Y.poly cert (raw_bounded R U hh e fill pad A coverage table cheap active)
  exact ⟨a,c,o⟩

theorem raw_runs (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W X J R U) (load : Timely R) (fast : Fast U) :
    (rawGames G).Runs (rawTests J (scheme U) hh e fill pad (originals q A) false) :=
  raw_permits pn pm pq ph pN pl G base actor admit load fast false (by simp)

theorem raw_accepts (G : RawGames h W Y true S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W X J R U) (load : Timely R) (fast : Fast U) :
    (rawGames G).Accepts (rawTests J (scheme U) hh e fill pad (originals q A)) :=
  let ok := fun c ↦ raw_permits (hh := hh) pn pm pq ph pN pl G base actor admit load fast c
    (fun _ ↦ rfl)
  ⟨fun c ↦ (ok c).keys,fun c ↦ (ok c).cipher,fun c ↦ (ok c).root⟩

end Original

section DerivedOutput

variable {W : FlexPermit P bits m q N L} {Y : FlexPolicy P bits m q σ}
    {B : DerivedCode P bits m q σ} {V : TaggedKit P X bits m q N L}

def flexGames (G : FlexGames h W Y both S len enc) :
    Prefix.Auto.DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (FlexCert W Y both) Y.unit
  fastE := DerivedTests.Cipher (FlexCert W Y both) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

include pn pm pq ph pN pl

theorem flex_permits (G : FlexGames h W Y both S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) (admit : W X J R V) (load : Timely R) (fast : Fast V)
    (coverage : Bool) (allow : coverage = true → both = true) :
    (flexGames G).Runs (flexTests J (scheme V) hh enc fill pad (Actor.tagged B) coverage) := by
  have cert := FlexCert.run (W := W) (Y := Y) R V hh enc fill pad B coverage allow
    admit load fast base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨v,pv,cheap⟩ := fast
  obtain ⟨u,pu,active⟩ := actor.2
  have pr := Kit.tagged_poly pm pq ph pl (work_poly pq pu) pv
  obtain ⟨a,c⟩ := DerivedTests.permits (Phase.Meter.slots_short pn pq pN pl.clog_two)
    ph (sizes_poly pm pq ph) (total_poly coverage pn pm pq ph pN pl pb pr pu pv)
    Y.poly cert (flex_bounded R V hh enc fill pad B coverage table cheap active)
  exact ⟨a,c⟩

theorem flex_runs (G : FlexGames h W Y both S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) (admit : W X J R V) (load : Timely R) (fast : Fast V) :
    (flexGames G).Runs (flexTests J (scheme V) hh enc fill pad (Actor.tagged B) false) :=
  flex_permits pn pm pq ph pN pl G base actor admit load fast false (by simp)

theorem flex_accepts (G : FlexGames h W Y true S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B) (admit : W X J R V) (load : Timely R) (fast : Fast V) :
    (flexGames G).Accepts (flexTests J (scheme V) hh enc fill pad (Actor.tagged B)) :=
  let ok := fun c ↦ flex_permits (hh := hh) pn pm pq ph pN pl G base actor admit load fast c
    (fun _ ↦ rfl)
  ⟨fun c ↦ (ok c).keys,fun c ↦ (ok c).cipher⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
