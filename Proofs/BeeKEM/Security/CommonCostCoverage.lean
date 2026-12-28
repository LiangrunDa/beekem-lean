module

public import Proofs.BeeKEM.Security.CommonCostProbe
public import Proofs.BeeKEM.Security.CommonCostTests
public import Proofs.BeeKEM.Security.CommonMassOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory Batch.Path IdealSecret
open scoped ENNReal
open Lottery (Short RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice)
open Residual (Rules)

variable {P : Nat → Suite} {m q h L M bits p v u : Nat → Nat} {σ : Nat → Type}
    {J : Series m q L M} {r : Rules m}

abbrev Checks (r : Rules m) := ∀ z k, Checker (r z k)

def CheckTime (R : Checks r) (q v : Nat → Nat) := ∀ z k, 1 ≤ k → (R z k).Within (q z) (v z)

def unconditional (m : Nat → Nat) : Checks (fun z _ ↦ Mass.any (m z)) :=
  fun z _ ↦ Checker.unconditional (m z)

theorem unconditional_cost (m q : Nat → Nat) :
    CheckTime (unconditional m) q (fun _ ↦ 1) :=
  fun _ _ _ ↦ Checker.unconditional_within

def score (m : Nat → Nat) : Checks (fun z k ↦ verdict (U := User (m z)) k) :=
  fun z k ↦ Checker.score (m z) k

theorem score_cost (m : Nat → Nat) (pq : PolyBound q) :
    ∃ v, PolyBound v ∧ CheckTime (score m) q v :=
  let n := pq.add (PolyBound.const 1)
  ⟨_,(Cost.check_poly n n).add (PolyBound.const 2),fun _ _ _ ↦ Checker.score_within⟩

namespace Coverage

variable (V : Engine J) (R : Checks r) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

abbrev cost (m q h p v u : Nat → Nat) :=
  fun z ↦ Program.probeBound (q z) (h z) (sizes m q h z) (p z) (v z) (u z)

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pv : PolyBound v) (pu : PolyBound u) : PolyBound (cost m q h p v u) :=
  Program.probe_poly pq ph (sizes_poly pm pq ph) pp pv pu

def rawDevices : Original.Devices (Mass.rawPlans J r hh e fill (originals q A) pad) :=
  fun z k ↦ (V z k).rawProbe (R z k) (hh z) (fill z) (pad z) (e z) (A z)

def flexDevices : Flex.Machine.Devices (Mass.flexPlans J r hh enc fill (tagged B) pad) :=
  fun z k ↦ (V z k).flexProbe (R z k) (hh z) (fill z) (B z) (pad z) (enc z)

theorem raw_bounded (limit : Engine.Bounded V p) (check : CheckTime R q v) (price : RawPrice q u A) :
    Original.Bounded (rawDevices V R hh e fill A pad) (cost m q h p v u) :=
  fun z k pos ↦ (V z k).rawProbe_steps (R z k) (hh z) (fill z) (pad z) (e z) (A z)
    (limit z k pos) (check z k pos) (price z)

theorem flex_bounded (limit : Engine.Bounded V p) (check : CheckTime R q v) (price : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices V R hh enc fill B pad) (cost m q h p v u) :=
  fun z k pos ↦ (V z k).flexProbe_steps (R z k) (hh z) (fill z) (B z) (pad z) (enc z)
    (limit z k pos) (check z k pos) (price z)

inductive RawPair (X : RawPolicy P bits m σ) (h : Nat → Nat) :
    Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | regular (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
      RawPair X h (rawPlans J hh e fill (originals q A) pad) (Engine.rawDevices V hh e fill A pad)
  | extra (hh : ∀ z, 0 < h z)
      (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
      (A : Meter.Actor.Original P bits m σ) (pad : ∀ z, Bits (bits z))
      (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
      RawPair X h (Mass.rawPlans J r hh e fill (originals q A) pad) (rawDevices V R hh e fill A pad)

inductive FlexPair (X : FlexPolicy P bits m q σ) (h : Nat → Nat) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) where
  | regular (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
      FlexPair X h (flexPlans J hh enc fill (tagged B) pad) (Engine.flexDevices V hh enc fill B pad)
  | extra (hh : ∀ z, 0 < h z)
      (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
      (B : DerivedCode P bits m q σ) (pad : ∀ z, Bits (bits z))
      (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
      FlexPair X h (Mass.flexPlans J r hh enc fill (tagged B) pad) (flexDevices V R hh enc fill B pad)

section Security

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {V R hh e enc fill A B pad} {loss : Nat → Nat}

variable (dual : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : Short L) (pb : PolyBound loss) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * loss z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (pv : PolyBound v) (limit : Engine.Bounded V p) (check : CheckTime R q v)

include dual pm pq ph pl pb positive size fixed small room pp pv limit check

theorem raw {X : RawPolicy P bits m σ}
    (valid : ∀ z k, 1 ≤ k → ∃ use, Mass.Strong (J z k) (r z k) use ∧
      Public.Reads use (originals q A z))
    (rare : UniformSmall (Residual.magnitude (Mass.rawRisk J r hh K e S (originals q A))))
    (games : OriginalTests S len (RawPair V R X h) X.unit e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have addr := pl.mul (pq.add (PolyBound.const 1)).clog_two
  obtain ⟨x,y,z⟩ := OriginalTests.permits (cert := RawPair V R X h) addr ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pp pu) X.poly (.regular hh e fill A pad base actor)
    (Engine.raw_bounded V hh e fill A pad limit price)
  obtain ⟨a,d,o⟩ := OriginalTests.permits (cert := RawPair V R X h) addr ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pv pu) X.poly (.extra hh e fill A pad base actor)
    (raw_bounded V R hh e fill A pad limit check price)
  exact Mass.raw_one dual pm pq ph pb positive size fixed small (Meter.Actor.originals_limit q A)
    room valid rare games.independent games.lengths games.nike games.se games.output x y z a d o

theorem flex {X : FlexPolicy P bits m q σ} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Mass.Strong (J z k) (r z k) use ∧
      ∀ t, Public.Reads use (tagged B z t))
    (rare : UniformSmall (Residual.magnitude (Mass.flexRisk J r hh K e S (tagged B) enc decode)))
    (games : DerivedTests S len (FlexPair V R X h) X.unit enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X B) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  obtain ⟨u,pu,price⟩ := actor.2
  have addr := pl.mul (pq.add (PolyBound.const 1)).clog_two
  obtain ⟨x,y⟩ := DerivedTests.permits (cert := FlexPair V R X h) addr ph (sizes_poly pm pq ph)
    (Engine.cost_poly pm pq ph pp pu) X.poly (.regular hh enc fill B pad base actor)
    (Engine.flex_bounded V hh enc fill B pad limit price)
  obtain ⟨a,d⟩ := DerivedTests.permits (cert := FlexPair V R X h) addr ph (sizes_poly pm pq ph)
    (cost_poly pm pq ph pp pv pu) X.poly (.extra hh enc fill B pad base actor)
    (flex_bounded V R hh enc fill B pad limit check price)
  exact Mass.flex_one parse dual pm pq ph pb positive size fixed small (Meter.Actor.tagged_limit B)
    room valid games.uniformKey rare games.independent games.lengths games.nike games.se x y a d

end Security

end Coverage

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
