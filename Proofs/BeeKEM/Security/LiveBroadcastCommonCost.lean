module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonFamily
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Compile

variable {m : Nat}

def source (a : User m) (p more q : Nat) : Source (menu a p more q) :=
  Source.byBits
    (fun _ b ↦ ⟨decide (some b ≠ some a), 20⟩)
    (fun _ j ↦ ⟨decide (min (low q p) (high q p more) ≤ j ∧ j ≤ high q p more), 20⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem source_within (a : User m) (p more q : Nat) :
    (source a p more q).Within (Source.cache m q 20) :=
  Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

namespace Family

variable {m q : Nat → Nat} (a : ∀ z, User (m z)) (p more : Nat → Nat)

def catalog (q : Nat → Nat) : Catalog m q (fun _ ↦ 1) :=
  fun z _ ↦ menu (a z) (p z) (more z) (q z)

def builders (q : Nat → Nat) : Builders (catalog a p more q) :=
  fun z _ ↦ source (a z) (p z) (more z) (q z)

def buildCost (m q : Nat → Nat) := fun z ↦ Source.cache (m z) (q z) 20

theorem build_time (q : Nat → Nat) : BuildTime (builders a p more q) (buildCost m q) :=
  fun z _ _ ↦ source_within (a z) (p z) (more z) (q z)

theorem build_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (buildCost m q) :=
  Source.cache_poly pm pq (PolyBound.const 20)

def engine (q : Nat → Nat) : Engine (series a p more q) :=
  search (builders a p more q) (unrestrictedReaders m)

def cost (m q : Nat → Nat) :=
  Common.Compile.price m q (fun _ ↦ 1) (buildCost m q) (fun _ ↦ 1)

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (cost m q) :=
  price_poly pm pq (PolyBound.const 1) (build_poly pm pq) (PolyBound.const 1)

theorem bounded (q : Nat → Nat) : Engine.Bounded (engine a p more q) (cost m q) :=
  Common.Compile.bounded _ _ (build_time a p more q) (read_all m)

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
