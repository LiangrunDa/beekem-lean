module

public import Proofs.BeeKEM.Security.CommonAutoProbability
public import Proofs.BeeKEM.Security.CommonRouteCensusOne

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

structure Scheme (P : Nat → Suite) (X I : Nat → Type) (bits m q L : Nat → Nat) where
  menu : ∀ z : Nat, Nat → X z → Menu (m z) (q z) (L z)
  initial : ∀ z : Nat, Nat → I z → User (m z) → Bool
  look : ∀ z : Nat, Nat → I z → Observer (P z) (bits z) (m z) (X z)

abbrev Basic (P : Nat → Suite) (X : Nat → Type) :=
  Scheme P X (fun _ ↦ Unit)

abbrev Tagged (P : Nat → Suite) (X : Nat → Type) (bits m q : Nat → Nat) :=
  Scheme P X (fun z ↦ Tags (P z) (q z)) bits m q

variable {I : Nat → Type}

def Scheme.designs (U : Scheme P X I bits m q L) :
    Route.Meter.Designs (fun z ↦ Report (X z) (m z) (q z)) m q L (fun _ ↦ 1) :=
  fun z k ↦ plan (U.menu z k) (all (m z)) k

def lift (U : Basic P X bits m q L) : Tagged P X bits m q L where
  menu := U.menu
  initial z k _ := U.initial z k ()
  look z k _ := U.look z k ()

def everyone (m : Nat → Nat) : Residual.Rules m :=
  fun z _ ↦ Mass.any (m z)

variable (U : Tagged P X bits m q L) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (fill : ∀ z, (P z).SK)
    (g : ∀ z, MapKey (P z) (bits z))

def scripts : Policies P (fun z ↦ Report (X z) (m z) (q z)) m q h :=
  fun z k ↦ trees k (U.initial z k) (U.look z k) (A z) (hh z) (fill z) (g z)

def scriptsRaw (U : Basic P X bits m q L) (A : Actors P bits m) :
    Tuples P (fun z ↦ Report (X z) (m z) (q z)) m q h :=
  fun z k ↦ (decideTree (q := q z) (U.initial z k ()) (hh z) (fill z) (plain (e z)) k
    (opening (U.initial z k ()) (U.look z k ()) (A z))).remember

def Low : Prop := UniformSmall fun z k ↦
  law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))
    (missing (U.menu z k) k (U.initial z k) (U.look z k)
      (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) false)

theorem approved :
    Census.Approved (paths U.designs (scripts U hh A fill g)) (spread U.designs)
      (everyone m) S A :=
  fun z k _ ↦ ⟨stable _ _,audit (U.menu z k) k (A z) (S z) _⟩

theorem small_risk (v : Dual.Consistent K S) (matchKey : ∀ z, Matches (g z) (e z) (f z))
    (low : Low U hh K e S f A) :
    UniformSmall (Residual.magnitude
      (Census.risk (paths U.designs (scripts U hh A fill g)) (spread U.designs)
        (everyone m) hh K e S f A)) := by
  apply UniformSmall.mono low
  intro z k _
  have eq := expected_eq (U.menu z k) k (U.initial z k) (U.look z k)
    (f z) (A z) (S z) (hh z) (fill z) (g z) (matchKey z) (v z)
  have pos : 0 ≤ expected (U.menu z k) k (U.initial z k) (U.look z k)
      (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (S z) := measureReal_nonneg
  exact le_of_eq ((congrArg (fun r ↦ ENNReal.ofReal |r|) eq).trans
    ((congrArg ENNReal.ofReal (abs_of_nonneg pos)).trans (ofReal_measureReal (measure_ne_top _ _))))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
