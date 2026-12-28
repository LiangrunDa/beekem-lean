module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierCost
public import Proofs.BeeKEM.Security.CommonPackCostMain
public import Proofs.BeeKEM.Security.CommonPackSyntaxActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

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

def routines (m q : Nat → Nat) (r : Nat) : Routines (tables m q r) :=
  fun z _ ↦ Work.routine (m z) (q z) r

theorem timed (pq : PolyBound q) (r : Nat) : Timed (routines m q r) :=
  ⟨_,Work.charge_poly pq r,fun _ _ _ ↦ Work.fast ..⟩

def bundle (m q : Nat → Nat) (r : Nat) : Bundle (schedule m q r) :=
  Bundle.including (fun _ ↦ positive ..) (routines m q r)

theorem cheap (pq : PolyBound q) (r : Nat) : (bundle m q r).Cheap :=
  Bundle.including_cheap _ _ pq (timed pq r)

def Approved (r : Nat) (A : Derived.Actors P bits m q) : Prop :=
  ∀ z tags, Policy r (A z tags)

theorem approved {A : Derived.Actors P bits m q}
    (G : ∀ z, Syntax.Form (User (m z))) (actor : ∀ z tags, (G z).Allows (A z tags))
    (check : ∀ z, verify (G z) = true) (size : ∀ z, budget (G z) ≤ r) : Approved r A :=
  fun z y ↦ Policy.of_form (check z) (size z) (actor z y)

theorem approved_program (C : ∀ z, Syntax.Program (P z) (bits z) (m z) (q z))
    (check : ∀ z, verify (C z).spec = true) (size : ∀ z, budget (C z).spec ≤ r) :
    Approved r (Syntax.Program.actors C) :=
  approved (fun z ↦ (C z).spec) (fun z tags ↦ Syntax.Program.allows C z 1 le_rfl tags)
    check size

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
