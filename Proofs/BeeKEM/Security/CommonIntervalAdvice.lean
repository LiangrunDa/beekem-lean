module

public import Proofs.BeeKEM.Security.CommonIntervalCompression
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open Cost (Tick)
open Compile (Catalog Schedule Builders BuildTime Readers ReadTime)

namespace Advice

section Finite

variable {m q L : Nat}

abbrev Store (m q L : Nat) := Vector (Vector Bool (m+1) × Vector Bool (q+1)) L

def save (C : Menu m q L) : Store m q L :=
  Vector.ofFn fun j ↦ (Vector.ofFn (C.mask j).initial, Vector.ofFn (C.mask j).row)

def initial (V : Store m q L) (j : Fin L) (x : User m) : Tick Bool :=
  ⟨(V[j.val].1)[x.val], 4⟩

def row (V : Store m q L) (j : Fin L) (i : Slot q) : Tick Bool :=
  ⟨(V[j.val].2)[i.val], 4⟩

def source (C : Menu m q L) : Compile.Source C :=
  Compile.Source.byBits (initial (save C)) (row (save C))
    (fun _ _ ↦ by simp only [initial, save, Vector.getElem_ofFn, Fin.eta])
    (fun _ _ ↦ by simp only [row, save, Vector.getElem_ofFn, Fin.eta])

theorem within (C : Menu m q L) : (source C).Within (Compile.Source.cache m q 4) :=
  Compile.Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

end Finite

variable {m q L p a : Nat → Nat} {use : Schedule m}
    {U : Readers use}

def bits (m q L : Nat → Nat) := fun z ↦ L z * (m z+1+(q z+1))

theorem bits_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (bits m q L) :=
  pl.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))

theorem compact_poly (pm : PolyBound m) (pq : PolyBound q) (pa : PolyBound a) :
    PolyBound (bits m q (width m q a)) := bits_poly pm pq (width_poly pm pq pa)

def buildCost (m q : Nat → Nat) := fun z ↦ Compile.Source.cache (m z) (q z) 4

def builders (C : Catalog m q L) : Builders C := fun z k ↦ source (C z k)

theorem time (C : Catalog m q L) : BuildTime (builders C) (buildCost m q) :=
  fun z k _ ↦ within (C z k)

theorem build_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (buildCost m q) :=
  Compile.Source.cache_poly pm pq (PolyBound.const 4)

def cost (m q L p : Nat → Nat) := Compile.price m q L (buildCost m q) p

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) : PolyBound (cost m q L p) :=
  Compile.price_poly pm pq pl (build_poly pm pq) pp

def search (C : Catalog m q L) (U : Readers use) : Compile.Engine (Compile.series C use) :=
  Compile.search (builders C) U

theorem bounded (C : Catalog m q L) (access : ReadTime U p) :
    Compile.Engine.Bounded (search C U) (cost m q L p) :=
  Compile.bounded _ _ (time C) access

end Advice

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
