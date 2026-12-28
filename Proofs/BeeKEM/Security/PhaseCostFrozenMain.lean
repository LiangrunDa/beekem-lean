module

public import Proofs.BeeKEM.Security.PhaseCostFrozen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)

variable {b : Nat → Nat} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat}
    {both : Bool}
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L) (pc : PolyBound b)
    (pb : PolyBound bits) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

open Compile (Catalog Builders BuildTime)

variable {C : Catalog m q L} {D : Builders C} (built : BuildTime D b)
    (marked : ∀ z k i x, ((C z k).mask i).initial x = true)

def Checked (C : Catalog m q L) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (A : Derived.Actors P bits m q) :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ (i : Wide.Slot (q z)) t,
    let T := ((generate _ _ _ (hh z) (K z) (e z)).derived (f z)).game.run
      (A z (Derived.tags x)) k (switch (i.val+1)) (x,t)
    Game.Accept k true T → Phase.check (C z k) (Common.all (m z)) k T = true

include v pm pq ph pl pc pb fixed small room built marked

theorem raw_frozen {W : RawPermit P bits m q (Wide.budget q) L} {Y : RawPolicy P bits m σ}
    {A : Actor.Original P bits m σ}
    (G : RawGames h W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A)
    (admit : W _ (each q) (next q) (fixedRaw P bits D))
    (success : Checked C hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_rare v pm pq ph pl (pq.add (PolyBound.const 1)) pb fixed small room
    G base actor admit (singles_timely q) (stop_fast _ _ _ _ pc built)
    (frozen_rare C hh K e S _ _ marked success)

theorem flex_frozen {W : FlexPermit P bits m q (Wide.budget q) L} {Y : FlexPolicy P bits m q σ}
    {B : DerivedCode P bits m q σ} (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y both S len enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y B)
    (admit : W _ (each q) (next q) (fixedFlex P bits D))
    (success : Checked C hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged B)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged B) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged B) enc decode) :=
  flex_rare v pm pq ph pl (pq.add (PolyBound.const 1)) pb fixed small room
    parse G base actor admit (singles_timely q) (stop_fast _ _ _ _ pc built)
    (frozen_rare C hh K e S _ _ marked success)

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
