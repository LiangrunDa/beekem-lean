module

public import Proofs.BeeKEM.Security.CommonIntervalMenu
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open Compile

def source (m q : Nat) : Compile.Source (menu m q) :=
  Compile.Source.byBits
    (fun r u ↦ ⟨((menu m q).mask r).initial u, 16⟩)
    (fun r i ↦ ⟨((menu m q).mask r).row i, 16⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem source_within (m q : Nat) :
    (source m q).Within (Compile.Source.cache m q 16) :=
  Compile.Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

def size (m q : Nat → Nat) := fun z ↦ width (m z) (q z)

def buildCost (m q : Nat → Nat) := fun z ↦ Compile.Source.cache (m z) (q z) 16

def catalog (m q : Nat → Nat) : Catalog m q (size m q) := fun z _ ↦ menu (m z) (q z)

def builders (m q : Nat → Nat) : Builders (catalog m q) := fun z _ ↦ source (m z) (q z)

theorem build_time (m q : Nat → Nat) : BuildTime (builders m q) (buildCost m q) :=
  fun z _ _ ↦ source_within (m z) (q z)

variable {m q p : Nat → Nat}

theorem size_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (size m q) :=
  width_poly pm pq

theorem build_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (buildCost m q) :=
  Compile.Source.cache_poly pm pq (PolyBound.const 16)

def totalCost (m q p : Nat → Nat) := Compile.price m q (size m q) (buildCost m q) p

theorem total_poly (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (totalCost m q p) :=
  Compile.price_poly pm pq (size_poly pm pq) (build_poly pm pq) pp

theorem total_time {use : Schedule m} {U : Readers use} (access : ReadTime U p) :
    Engine.Bounded (Compile.search (builders m q) U) (totalCost m q p) :=
  Compile.bounded _ _ (build_time m q) access

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
