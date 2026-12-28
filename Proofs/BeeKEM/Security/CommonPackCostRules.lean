module

public import Proofs.BeeKEM.Security.CommonPackCostFamily
public import Proofs.BeeKEM.Security.CommonPackSchedule
public import Proofs.BeeKEM.Security.CommonCostCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Select.Meter (Actor)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Compile (Engine)
open Lottery (Short RawPolicy FlexPolicy)

open Online (Schedule)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h B u : Nat → Nat}

abbrev Tables (m q B : Nat → Nat) := ∀ z, Nat → Online (m z) (q z) (B z)
abbrev Cuts (m q : Nat → Nat) := ∀ z, Nat → Slice (m z) (q z)
abbrev Routines (D : Tables m q B) := ∀ z k, Routine (D z k)
abbrev Windows (cut : Cuts m q) := ∀ z k, Slicer (cut z k)

def Timed {D : Tables m q B} (V : Routines D) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (V z k).Within (p z)

def Quick {cut : Cuts m q} (T : Windows cut) : Prop :=
  ∃ c, PolyBound c ∧ ∀ z k, 1 ≤ k → (T z k).Within (c z)

def AccessFast {use : Compile.Schedule m} (U : Compile.Readers use) : Prop :=
  ∃ a, PolyBound a ∧ Compile.ReadTime U a

structure Bundle (F : Schedule m q B) where
  table : Routines F.table
  slice : Windows F.slice
  use : Compile.Readers F.use

namespace Bundle

variable {F : Schedule m q B} {D : Tables m q B} (V : Bundle F)

structure Cheap : Prop where
  table : Timed V.table
  slice : Quick V.slice
  use : AccessFast V.use

def earlier (pos : ∀ z, 0 < B z) (R : Routines D) : Bundle (Online.earlier pos D) :=
  ⟨R,fun _ _ ↦ Slicer.before,Compile.unrestrictedReaders m⟩

def including (pos : ∀ z, 0 < B z) (R : Routines D) : Bundle (Online.including pos D) :=
  ⟨R,fun _ _ ↦ Slicer.through,Compile.unrestrictedReaders m⟩

theorem earlier_cheap (pos : ∀ z, 0 < B z) (R : Routines D)
    (pq : PolyBound q) (fast : Timed R) : (earlier pos R).Cheap :=
  ⟨fast,⟨_,Slicer.price_poly pq,fun _ _ _ ↦ Slicer.before_within⟩,
    ⟨_,PolyBound.const 1,Compile.read_all m⟩⟩

theorem including_cheap (pos : ∀ z, 0 < B z) (R : Routines D)
    (pq : PolyBound q) (fast : Timed R) : (including pos R).Cheap :=
  ⟨fast,⟨_,Slicer.price_poly pq,fun _ _ _ ↦ Slicer.through_within⟩,
    ⟨_,PolyBound.const 1,Compile.read_all m⟩⟩

def engine : Engine F.designs :=
  fun z k ↦ (V.table z k).program (V.slice z k) (F.pos z) k (V.use z k)

theorem ready (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B)
    (cheap : V.Cheap) : Ready V.engine := by
  obtain ⟨p,pp,work⟩ := cheap.table
  obtain ⟨c,pc,clip⟩ := cheap.slice
  obtain ⟨a,pa,read⟩ := cheap.use
  exact ⟨_,Routine.price_poly pm pq pb pp pc pa,fun z k hk ↦
    (V.table z k).program_within (V.slice z k) (F.pos z) k (V.use z k)
      (work z k hk) (clip z k hk) (read z k hk)⟩

variable (hh : ∀ z, 0 < h z) (g : ∀ z, MapKey (P z) (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (A : Actor.Original P bits m σ) (T : DerivedCode P bits m q σ)
    (enc : ∀ z, (P z).DK → Bits (bits z))

def devices : Locators (F.locators hh g fill pad e (Actor.tagged T)) :=
  fun z k ↦ ((V.table z k).scan.locator (V.slice z k) (hh z) (g z) (fill z)
    k (T z) (pad z)).checked (e z)

theorem fast (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Cheap) (pu : PolyBound u) (play : FlexPrice u T) :
    Fast (V.devices hh g fill pad e T) := by
  obtain ⟨p,pp,work⟩ := cheap.table
  obtain ⟨c,pc,clip⟩ := cheap.slice
  have pr := Scanner.price_poly pm pq ph pp pc pu
  exact ⟨_,Locator.price_poly pn pm pq ph pr,fun z k hk ↦
    Locator.checked_within (e z) _ (Scanner.locator_within _ (V.slice z k) (hh z)
      (g z) (fill z) k (T z) (pad z) ((V.table z k).scan_within (work z k hk))
      (clip z k hk) (play z))⟩

def raw : Locators (F.locators hh (fun z ↦ plain (e z)) fill pad e
    (fun z _ ↦ originals q A z)) :=
  V.devices hh (fun z ↦ plain (e z)) fill pad e (fun z ↦ Actor.fixed (q z) (A z))

theorem raw_fast (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (cheap : V.Cheap) (pu : PolyBound u) (play : RawPrice q u A) :
    Fast (V.raw hh fill pad e A) :=
  V.fast hh (fun z ↦ plain (e z)) fill pad e (fun z ↦ Actor.fixed (q z) (A z))
    pn pm pq ph cheap pu (fun z ↦ Actor.fixed_fits (play z))

def flex : Locators (F.locators hh (fun z ↦ derived (enc z)) fill pad e (Actor.tagged T)) :=
  V.devices hh (fun z ↦ derived (enc z)) fill pad e T

theorem flex_fast (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (cheap : V.Cheap) (pu : PolyBound u) (play : FlexPrice u T) :
    Fast (V.flex hh fill pad e T enc) :=
  V.fast hh (fun z ↦ derived (enc z)) fill pad e T pn pm pq ph cheap pu play

end Bundle

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
