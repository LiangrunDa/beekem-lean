module

public import Proofs.BeeKEM.Security.NeighborhoodLogs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height)

abbrev Tests (m q : Nat → Nat) := ∀ z, Nat → Condition (m z) (q z)

def width (m q L : Nat → Nat) (R : Nat) (z : Nat) := L z * size (m z) (q z) R

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (R : Nat) :
    PolyBound (width m q L R) := pl.mul (poly pm pq R)

variable (C : Meter.Menus m q L) (R : Nat)

def plans : Strategies m q (width m q L R) :=
  fun z k ↦ (expand (C z k) R).byRequired k

def feasible : Tests m q :=
  fun z k i t ↦ Near (C z k) R i (ReadyAt k i t)

def prefixes (m q : Nat → Nat) : Meter.Menus m q (fun _ ↦ 1) :=
  fun z _ ↦ through (m z) (q z)

def prefixTest (m q : Nat → Nat) (R : Nat) : Tests m q :=
  fun _ k i t ↦ Possible k i t ∧ (exceptions k i t).card ≤ R

theorem prefix_iff (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :
    feasible (prefixes m q) R z k i t ↔ prefixTest m q R z k i t :=
  (covers_iff _ _ _ _ _).symm.trans (covers_prefix _ _ _ _)

def Logs (test : Tests m q) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z))
    (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → Checked (Varying.positive q z) (K z) (e z) (f z) (S z) (A z) k (test z k)

variable {C R} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z)}
    {A : Derived.Actors P bits m q} {test test' : Tests m q}

theorem Logs.weaken (ok : Logs test K e S f A) (more : ∀ z k i t, test z k i t → test' z k i t) :
    Logs test' K e S f A :=
  fun z k hk ↦ (ok z k hk).mono (more z k)

theorem Logs.prefixes (ok : Logs (prefixTest m q R) K e S f A) :
    Logs (feasible (prefixes m q) R) K e S f A :=
  ok.weaken fun z k i t ↦ (prefix_iff _ z k i t).mpr

theorem Logs.scope (ok : Logs (feasible C R) K e S f A)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    ∀ z k, 1 ≤ k → Select.Scope (plans C R z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k :=
  fun z k hk ↦ (ok z k hk).near.scope (limit z) (Nat.lt_succ_self _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood
