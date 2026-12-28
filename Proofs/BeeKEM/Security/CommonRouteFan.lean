module

public import Proofs.BeeKEM.Security.CommonRouteRiskFamily
public import Proofs.BeeKEM.Security.LivePossible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (R : Routes P X m q h) (J : Meter.Designs X m q L M)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

local notation "G" => fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)

def IdealRare : Prop := UniformSmall fun z k ↦
  law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))
    (reject (R z k) (J z k) (G z) (f z) (A z) false)

def thin (d : Nat → Nat) : Exceptions P m q h :=
  fun z k ↦ failures R J hh K e f A z k \
    (G z).witnessed (f z) (fun x ↦ A z (Derived.tags x)) k
      (fun x ↦ Residual.outside (J z k (R z k x)).ok k) (d z)

theorem rare_of_witness {d : Nat → Nat} (pd : PolyBound d)
    (ideal : IdealRare R J hh K e S f A)
    (cost : UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) (thin R J hh K e f A d z k)) :
    Rare R J hh K e S f A := by
  apply (cost.add (UniformSmall.mul_poly ideal pd)).mono
  intro z k _
  exact (G z).measure_possible (f z) (fun x ↦ A z (Derived.tags x)) k
    (fun x ↦ Residual.outside (J z k (R z k x)).ok k)
    (draws (S z) (m z) (q z) (h z)) (d z)

theorem rare_iff_ideal {d : Nat → Nat} (pd : PolyBound d)
    (limit : ∀ z, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
      Public.Branching (A z (Derived.tags x)) (d z)) :
    Rare R J hh K e S f A ↔ IdealRare R J hh K e S f A := by
  constructor
  · intro rare
    apply UniformSmall.mono rare
    intro z k _
    let E := failures R J hh K e f A z k
    have fst : MeasurePreserving Prod.fst
        (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z)))
        (draws (S z) (m z) (q z) (h z)) := measurePreserving_fst
    exact (measure_mono (preimage (R z k) (J z k) (G z) (f z) (A z) false)).trans_eq
      (fst.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)
  · intro ideal
    apply (UniformSmall.mul_poly ideal pd).mono
    intro z k _
    exact (G z).measure_possible_of_fan (f z) (fun x ↦ A z (Derived.tags x)) k
      (fun x ↦ Residual.outside (J z k (R z k x)).ok k)
      (draws (S z) (m z) (q z) (h z)) (limit z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
