module

public import Proofs.BeeKEM.Security.PhaseRenewMain
public import Proofs.BeeKEM.Security.PhaseRenewRoutine
public import Proofs.BeeKEM.Security.CommonPackCostMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

abbrev Tables (m q : Nat → Nat) := ∀ z : Nat, Nat → Table (m z) (q z)

variable (T : Tables m q)

def policies : Rules m := fun z k ↦ (T z k).policy

def routines : Routines (rules (policies T) q) := fun z k ↦ (T z k).routine

def bundle : Bundle (scheme (policies T) q) :=
  Bundle.including (fun _ ↦ Nat.zero_lt_one) (routines T)

theorem cheap (pq : PolyBound q) : (bundle T).Cheap :=
  Bundle.including_cheap _ _ pq ⟨_,Table.price_poly pq,fun z k _ ↦ (T z k).within⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

variable {hh : ∀ z, 0 < h z} (v : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

variable {σ : Nat → Type} {Z : Bundle.Class m q (fun _ ↦ 1)}
    {len : ∀ z, (P z).SK → Nat} (pn : PolyBound bits)

include v pn pm pq ph fixed small room

theorem raw_metered {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (ok : Rare (q := q) (policies T) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z))
    (G : Bundle.RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z (scheme (policies T) q) (bundle T)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  (bundle T).raw_rare v pn pm pq ph (PolyBound.const 1) fixed small room (cheap T pq)
    (reads _ _) ok.transfer G base actor admit

theorem flex_metered {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ok : Rare (policies T) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A))
    (G : Bundle.FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : Z (scheme (policies T) q) (bundle T)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  (bundle T).flex_rare v pn pm pq ph (PolyBound.const 1) fixed small room (cheap T pq)
    parse (reads _ _) ok.transfer G base actor admit

end Renew
end Proofs.BeeKEM.Security.Live.Phase
