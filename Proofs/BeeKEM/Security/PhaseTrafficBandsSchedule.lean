module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsPolicy
public import Proofs.BeeKEM.Security.PhaseTrafficBandsCost
public import Proofs.BeeKEM.Security.CommonPackCostMain
public import Proofs.BeeKEM.Security.CommonPackSyntaxActor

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

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {r : Nat}

open IdealSecret SingleChallenge
open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

def counts (m q : Nat → Nat) (r : Nat) : Nat → Nat := fun z ↦ width (m z) (q z) r

def tables (m q : Nat → Nat) (r : Nat) : ∀ z, Nat → Online (m z) (q z) (counts m q r z) :=
  fun z _ ↦ table (m z) (q z) r

def schedule (m q : Nat → Nat) (r : Nat) : Online.Schedule m q (counts m q r) :=
  Online.including (fun _ ↦ positive ..) (tables m q r)

theorem reads (A : Derived.Actors P bits m q) (r : Nat) : (schedule m q r).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

def routines (m q : Nat → Nat) (r : Nat) : Routines (tables m q r) :=
  fun z _ ↦ Work.routine (m z) (q z) r

theorem timed (pm : PolyBound m) (pq : PolyBound q) (r : Nat) : Timed (routines m q r) :=
  ⟨_,Guard.price_poly pm pq (Work.price_poly pq (PolyBound.const r)),fun _ _ _ ↦ Work.fast ..⟩

def bundle (m q : Nat → Nat) (r : Nat) : Bundle (schedule m q r) :=
  Bundle.including (fun _ ↦ positive ..) (routines m q r)

theorem cheap (pm : PolyBound m) (pq : PolyBound q) (r : Nat) : (bundle m q r).Cheap :=
  Bundle.including_cheap _ _ pq (timed pm pq r)

def Approved (r : Nat) (A : Derived.Actors P bits m q) : Prop :=
  ∀ z tags, Policy r (q z) (A z tags)

theorem approved_program (C : ∀ z, Syntax.Program (P z) (bits z) (m z) (q z))
    (check : ∀ z, audit (C z).spec r (q z) = true ∨ precheck (C z).spec r = true) :
    Approved r (Syntax.Program.actors C) := by
  intro z tags Ω D
  have admits := Syntax.Program.allows C z 1 le_rfl tags
  rcases check z with ok|ok
  · exact Policy.of_audit ok admits D
  · exact Policy.of_precheck ok admits D

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ IdealSecret.Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scoped (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t → Accounted r (q z) k t

theorem sufficient (ok : Scoped hh K e S f A r) :
    (schedule m q r).Covered hh K e S f A := by
  intro z k pos
  refine (ok z k pos).mono fun x good y scored ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact derived D (f z) _ k (fun _ ↦ false) (x,y) pos (good y scored) scored

theorem of_policy (ok : Approved r A) : Scoped hh K e S f A r := by
  intro z k pos
  refine ae_of_all _ fun x y ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact ok z (Derived.tags x) D (f z) k pos (fun _ ↦ false) (x,y)

theorem covered (ok : Approved r A) : (schedule m q r).Covered hh K e S f A :=
  sufficient hh K e S f A (of_policy hh K e S f A ok)

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
