module

public import Proofs.BeeKEM.Security.PhaseRenewBranchPlayer
public import Proofs.BeeKEM.Security.PhaseRenewMeter
public import Proofs.BeeKEM.Security.CommonPackSyntaxActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

namespace BranchRule

variable {R : Policy m} {pre post tail : List (Query (User m))}
  {c : Nat} {r : Query (User m)}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

def Approved (R : Rules m) (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ tags, Allowed (R z k) (A z tags)

theorem approved {R : Rules m} {A : Derived.Actors P bits m q}
    (G : Syntax.Forms m) (actor : G.Allows A)
    (test : ∀ z k, 1 ≤ k → verify (R z k) (G z k) = true) : Approved R A :=
  fun z k hk tags ↦ allowed_of_verify (test z k hk) (actor z k hk tags)

theorem program {R : Rules m} (C : ∀ z, Syntax.Program (P z) (bits z) (m z) (q z))
    (test : ∀ z k, 1 ≤ k → verify (R z k) (C z).spec = true) :
    Approved R (Syntax.Program.actors C) :=
  approved (Syntax.Program.forms C) (Syntax.Program.allows C) test

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Approved.scored {R : Rules m} {A : Derived.Actors P bits m q} (ok : Approved R A)
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)} :
    Scored R hh K e S f A := by
  intro z k hk
  exact ae_of_all _ fun _ _ _ ↦ (ok z k hk _).trace _ _ _ _ _

variable (T : Tables m q)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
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
    (ok : Approved (q := q) (policies T) (fun z _ ↦ originals q A z))
    (G : Bundle.RawGames h Z Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : Z (scheme (policies T) q) (bundle T)) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Renew.raw_metered T v pm pq ph fixed small room pn ok.scored.rare G base actor admit

theorem flex_metered {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (ok : Approved (policies T) (Actor.tagged A))
    (G : Bundle.FlexGames h Z Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : Z (scheme (policies T) q) (bundle T)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Renew.flex_metered T v pm pq ph fixed small room pn parse ok.scored.rare G base actor admit

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
