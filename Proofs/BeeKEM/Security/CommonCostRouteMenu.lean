module

public import Proofs.BeeKEM.Security.CommonCostRoutePolicy
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Compile (Source AccessCode)
open Lottery (Short)

abbrev Menus (X : Nat → Type) (m q L : Nat → Nat) :=
  ∀ z : Nat, Nat → X z → Menu (m z) (q z) (L z)

abbrev Accesses (X : Nat → Type) (m : Nat → Nat) := ∀ z : Nat, Nat → X z → Access (m z)

variable {P : Nat → Suite} {X : Nat → Type} {m q h L b p r : Nat → Nat}
    (C : Menus X m q L) (use : Accesses X m)

abbrev Builders := ∀ z k i, Source (C z k i)
abbrev Readers := ∀ z k i, AccessCode (use z k i)

def design : Designs X m q L (fun _ ↦ 1) := fun z k i ↦ (C z k i).design k (use z k i)

variable {C use} (V : Builders C) (W : Readers use)

def search : Implement (design C use) := fun z k i ↦ (V z k i).program (W z k i) k

def BuildTime (b : Nat → Nat) := ∀ z k, 1 ≤ k → ∀ i, (V z k i).Within (b z)

def ReadTime (p : Nat → Nat) := ∀ z k, 1 ≤ k → ∀ i, (W z k i).Within (p z)

theorem bounded (build : BuildTime V b) (access : ReadTime W p) :
    Bounded (search V W) (Compile.price m q L b p) :=
  fun z k hk i ↦ (V z k i).within (W z k i) k (build z k hk i) (access z k hk i)

theorem raw_menu {pick : Originals P X m q h L} {U : Choose pick}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) (pr : PolyBound r)
    (build : BuildTime V b) (access : ReadTime W p) (route : RawTime U r) :
    RawReady (search V W) U :=
  ⟨pl.clog_two,⟨_,Compile.price_poly pm pq pl pb pp,bounded V W build access⟩,⟨_,pr,route⟩⟩

theorem flex_menu {tag : Tagged P X m q h L} {T : ChooseTag tag}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) (pr : PolyBound r)
    (build : BuildTime V b) (access : ReadTime W p) (route : FlexTime T r) :
    FlexReady (search V W) T :=
  ⟨pl.clog_two,⟨_,Compile.price_poly pm pq pl pb pp,bounded V W build access⟩,⟨_,pr,route⟩⟩

abbrev Masks (m q : Nat → Nat) := fun z ↦ Mask (m z) (q z)

def single {m q : Nat} (M : Mask m q) : Menu m q 1 where
  mask _ := M
  fallback := 0

def copy {m q : Nat} (M : Mask m q) : Source (single M) :=
  Source.byBits (fun _ a ↦ ⟨M.initial a,2⟩) (fun _ i ↦ ⟨M.row i,2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem copy_within {m q : Nat} (M : Mask m q) : (copy M).Within (Source.cache m q 2) :=
  Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

def copies (m q : Nat → Nat) : Builders (X := Masks m q) (L := fun _ ↦ 1)
    (m := m) (q := q) (fun _ _ i ↦ single i) := fun _ _ ↦ copy

def unlimited (X : Nat → Type) (m : Nat → Nat) : Readers (X := X) (m := m)
    (fun z _ _ ↦ all (m z)) := fun z _ _ ↦ Compile.unrestricted (m z)

def maskCode (m q : Nat → Nat) := search (copies m q) (unlimited (Masks m q) m)

theorem raw_masks {pick : Originals P (Masks m q) m q h (fun _ ↦ 1)} {U : Choose pick}
    (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r) (route : RawTime U r) :
    RawReady (maskCode m q) U :=
  raw_menu _ _ pm pq (PolyBound.const 1) (Source.cache_poly pm pq (PolyBound.const 2))
    (PolyBound.const 1) pr (fun _ _ _ i ↦ copy_within i)
    (fun _ _ _ _ ↦ AccessCode.unrestricted_within) route

theorem flex_masks {tag : Tagged P (Masks m q) m q h (fun _ ↦ 1)} {T : ChooseTag tag}
    (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r) (route : FlexTime T r) :
    FlexReady (maskCode m q) T :=
  flex_menu _ _ pm pq (PolyBound.const 1) (Source.cache_poly pm pq (PolyBound.const 2))
    (PolyBound.const 1) pr (fun _ _ _ i ↦ copy_within i)
    (fun _ _ _ _ ↦ AccessCode.unrestricted_within) route

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
