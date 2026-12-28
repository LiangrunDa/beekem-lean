module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

open Cost (Tick)
open Common.Pack.Meter (Routine Routines Timed Bundle)

def invert (b : Bool) (z : Tick Bool) : Tick Bool := ⟨toggle b z.value,z.steps+8⟩

def search (m q r : Nat) : Routine (basis m q r) where
  initial a x := invert (forward a) ((Work.runRaw m q r).initial (parts a).2 x)
  read a i xs := invert (forward a) ((Work.runRaw m q r).read (parts a).2 i xs)
  initial_value _ _ := by simp only [invert,Routine.initial_value,basis]
  read_value _ _ _ := by simp only [invert,Routine.read_value,basis]

theorem search_fast (m q r : Nat) : (search m q r).Within (Work.price q r + 8) :=
  ⟨fun a x ↦ Nat.add_le_add_right ((Work.raw_steps m q r).initial (parts a).2 x) 8,
    fun a i xs len size ↦
      Nat.add_le_add_right ((Work.raw_steps m q r).read (parts a).2 i xs len size) 8⟩

def routine (m q r : Nat) : Routine (online m q r) :=
  Guard.routine (search m q r) (Work.observe m q)

theorem fast (m q r : Nat) : (routine m q r).Within (Guard.price m q (Work.price q r + 8)) :=
  Guard.within _ _ (search_fast _ _ _) fun i xs len views ↦
    (Work.observe_steps m q r i xs len views).trans (Nat.le_add_right _ _)

variable {m q : Nat → Nat}

def sizes (m q : Nat → Nat) (r : Nat) : Nat → Nat := fun z ↦ total (m z) (q z) r

def family (m q : Nat → Nat) (r : Nat) : ∀ z, Nat → Online (m z) (q z) (sizes m q r z) :=
  fun z _ ↦ online (m z) (q z) r

def plan (m q : Nat → Nat) (r : Nat) : Online.Schedule m q (sizes m q r) :=
  Online.including (fun _ ↦ positive ..) (family m q r)

def programs (m q : Nat → Nat) (r : Nat) : Routines (family m q r) :=
  fun z _ ↦ routine (m z) (q z) r

theorem timed (pm : PolyBound m) (pq : PolyBound q) (r : Nat) : Timed (programs m q r) :=
  ⟨_,Guard.price_poly pm pq ((Work.price_poly pq (PolyBound.const r)).add (PolyBound.const 8)),
    fun _ _ _ ↦ fast ..⟩

def implementation (m q : Nat → Nat) (r : Nat) : Bundle (plan m q r) :=
  Bundle.including (fun _ ↦ positive ..) (programs m q r)

theorem cheap (pm : PolyBound m) (pq : PolyBound q) (r : Nat) : (implementation m q r).Cheap :=
  Bundle.including_cheap _ _ pq (timed pm pq r)

inductive Permitted (m q : Nat → Nat) (r : Nat) : Bundle.Class m q (sizes m q r) where
  | this : Permitted m q r (plan m q r) (implementation m q r)

theorem permitted : Permitted m q r (plan m q r) (implementation m q r) := .this

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
