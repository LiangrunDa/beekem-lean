module

public import Proofs.BeeKEM.Security.CommonCostRouteTable
public import Proofs.BeeKEM.Security.CommonCostRouteEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open MeasureTheory Batch.Path
open Compile (Source AccessCode)

variable {P : Nat → Suite} {m q h bits L s : Nat → Nat}

theorem stored_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (ps : PolyBound s) : PolyBound (fun z ↦ L z * ((m z+1)+(q z+1)) * (s z+1)) :=
  let one := PolyBound.const 1
  (pl.mul ((pm.add one).add (pq.add one))).mul (ps.add one)

namespace KeyTable

abbrev Family (m q L s : Nat → Nat) := ∀ z : Nat, Nat → KeyTable (m z) (q z) (L z) (s z)

abbrev Input (P : Nat → Suite) (m : Nat → Nat) := fun z ↦ Initial (P z) (m z)

variable (C : Family m q L s)

def routes (P : Nat → Suite) (m q h : Nat → Nat) : Routes P (Input P m) m q h :=
  fun _ _ ↦ initial id

def options (P : Nat → Suite) : Menus (Input P m) m q L := fun z k ↦ (C z k).menu

def sources (P : Nat → Suite) : Builders (options C P) := fun z k ↦ (C z k).source

def menuCode (P : Nat → Suite) :=
  search (sources C P) (unlimited (Input P m) m)

def casesAt (P : Nat → Suite) : Designs (Input P m) m q L (fun _ ↦ 1) :=
  design (options C P) (fun z _ _ ↦ all (m z))

def pick (P : Nat → Suite) (h : Nat → Nat) : Originals P (Input P m) m q h L :=
  fun z k j ↦ fromInitial ((C z k).mark j) id

def choose (P : Nat → Suite) (h : Nat → Nat) : Choose (pick C P h) :=
  fun z k j ↦ (C z k).picker j

theorem ready (P : Nat → Suite) (h : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (ps : PolyBound s) :
    RawReady (menuCode C P) (choose C P h) :=
  raw_menu (sources C P) (unlimited _ _) pm pq pl (Source.cache_poly pm pq (BitsCode.unit_poly ps))
    (PolyBound.const 1) (first_poly pm (PolyBound.const 1))
    (fun z k _ i ↦ (C z k).source_within i) (fun _ _ _ _ ↦ AccessCode.unrestricted_within)
    (fun z k _ j ↦ (C z k).picker_within j)

theorem agreement (K : ∀ z, Keys (P z)) (h : Nat → Nat) :
    ∀ z k : Nat, 1 ≤ k → ∀ j,
      RawMatch (routes P m q h z k) (branch (casesAt C P z k) j) (K z) (pick C P h z k j) :=
  fun z k _ j ↦ (C z k).aligned (k := k) (K z) (fun _ ↦ all (m z)) j

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem valid (h : Nat → Nat) (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) :
    Valid (routes P m q h) (casesAt C P) S A := by
  intro z k _
  refine ⟨(C z k).stable (fun _ ↦ all (m z)),menu_reads _ _ _ ?_⟩
  exact ae_of_all _ fun x ↦ by
    simpa only [all,eq_self] using Public.Reads.all (A z (Derived.tags x))

end KeyTable

namespace HeaderTable

abbrev Family (m q L s : Nat → Nat) := ∀ z : Nat, Nat → HeaderTable (m z) (q z) (L z) (s z)

abbrev Input (P : Nat → Suite) (m q : Nat → Nat) := fun z ↦ Both (P z) (m z) (q z)

variable (C : Family m q L s)

def routes (P : Nat → Suite) (m q h : Nat → Nat) : Routes P (Input P m q) m q h :=
  fun _ _ ↦ header Prod.mk

def options (P : Nat → Suite) : Menus (Input P m q) m q L := fun z k ↦ (C z k).menu

def sources (P : Nat → Suite) : Builders (options C P) := fun z k ↦ (C z k).source

def menuCode (P : Nat → Suite) :=
  search (sources C P) (unlimited (Input P m q) m)

def casesAt (P : Nat → Suite) : Designs (Input P m q) m q L (fun _ ↦ 1) :=
  design (options C P) (fun z _ _ ↦ all (m z))

def pick (P : Nat → Suite) (h : Nat → Nat) : Tagged P (Input P m q) m q h L :=
  fun z k j ↦ fromHeader ((C z k).mark j) Prod.mk

def choose (P : Nat → Suite) (h : Nat → Nat) : ChooseTag (pick C P h) :=
  fun z k j ↦ (C z k).picker j

theorem ready (P : Nat → Suite) (h : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (ps : PolyBound s) :
    FlexReady (menuCode C P) (choose C P h) :=
  flex_menu (sources C P) (unlimited _ _) pm pq pl (Source.cache_poly pm pq (BitsCode.unit_poly ps))
    (PolyBound.const 1) (header_poly pq pm (BitsCode.execute_poly (pm.add (PolyBound.const 1)) ps)
      (PolyBound.const 2))
    (fun z k _ i ↦ (C z k).source_within i) (fun _ _ _ _ ↦ AccessCode.unrestricted_within)
    (fun z k _ j ↦ (C z k).picker_within j)

theorem agreement (K : ∀ z, Keys (P z)) (h : Nat → Nat) :
    ∀ z k : Nat, 1 ≤ k → ∀ j,
      FlexMatch (routes P m q h z k) (branch (casesAt C P z k) j) (K z) (pick C P h z k j) :=
  fun z k _ j ↦ (C z k).aligned (k := k) (K z) (fun _ ↦ all (m z)) j

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem valid (h : Nat → Nat) (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) :
    Valid (routes P m q h) (casesAt C P) S A := by
  intro z k _
  refine ⟨(C z k).stable (fun _ ↦ all (m z)),menu_reads _ _ _ ?_⟩
  exact ae_of_all _ fun x ↦ by
    simpa only [all,eq_self] using Public.Reads.all (A z (Derived.tags x))

end HeaderTable

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
