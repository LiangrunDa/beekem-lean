module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorCost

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

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {r : Nat}

open IdealSecret SingleChallenge
open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

theorem reads (A : Derived.Actors P bits m q) (r : Nat) : (plan m q r).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ IdealSecret.Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scope (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t → Test r (q z) k t

theorem covered (ok : Scope hh K e S f A r) :
    (plan m q r).Covered hh K e S f A := by
  intro z k pos
  refine (ok z k pos).mono fun x good y scored ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact (good y scored).use (.derived D (f z) _ k (fun _ ↦ false) x y)

theorem of_scoped (ok : Scoped hh K e S f A r) : Scope hh K e S f A r := by
  intro z k pos
  refine (ok z k pos).mono fun x good y scored ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact Test.of_accounted (real_log_derived D k (x,y) (fun _ ↦ false) _ (f z))
    (.derived D (f z) _ k (fun _ ↦ false) x y) pos scored (good y scored)

theorem of_verified (C : ∀ z, Syntax.Form (User (m z)))
    (played : ∀ z tags, (C z).Allows (A z tags))
    (ok : ∀ z, verifyAll (C z) r (q z) = true) : Scope hh K e S f A r := by
  intro z k pos
  refine ae_of_all _ fun x y scored ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact (verify_iff _).mp (ok z) k pos _
    ((played z _).scored k D (f z) x y (fun _ ↦ false) scored)

theorem of_program (C : ∀ z, Syntax.Program (P z) (bits z) (m z) (q z))
    (check : ∀ z, verifyAll (C z).spec r (q z) = true) :
    Scope hh K e S f (Syntax.Program.actors C) r :=
  of_verified hh K e S f _ (fun z ↦ (C z).spec)
    (fun z tags ↦ Syntax.Program.allows C z 1 le_rfl tags) check

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
