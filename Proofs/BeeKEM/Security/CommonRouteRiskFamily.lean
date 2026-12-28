module

public import Proofs.BeeKEM.Security.CommonRouteRisk
public import Proofs.BeeKEM.Security.CommonRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev Exceptions (P : Nat → Suite) (m q h : Nat → Nat) :=
  ∀ z : Nat, Nat → Set (Draw (P z) (m z) (q z) (h z))

variable (R : Routes P X m q h) (J : Meter.Designs X m q L M)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def failures : Exceptions P m q h :=
  fun z k ↦ exposed (R z k) (J z k) (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (A z)

def Rare : Prop := UniformSmall fun z k ↦
  draws (S z) (m z) (q z) (h z) (failures R J hh K e f A z k)

theorem rare_iff :
    Rare R J hh K e S f A ↔
      ∃ E : Exceptions P m q h,
        (UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) (E z k)) ∧
        ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), x ∉ E z k →
          ∀ y, let t := Public.visible
                 (((generate (m z) (q z) (h z) (hh z) (K z) (e z)).derived (f z)).game.run
                   (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))
               Game.Accept k true t → (J z k (R z k x)).ok t = true := by
  constructor
  · intro small
    exact ⟨failures R J hh K e f A, small, fun _ _ _ ↦
      Filter.Eventually.of_forall fun _ hx ↦ (exposed_iff ..).mp hx⟩
  · rintro ⟨E,small,ok⟩
    apply small.mono
    intro z k hk
    apply measure_mono_ae
    exact (ok z k hk).mono fun x safe miss ↦ by
      by_contra good
      exact (exposed_iff ..).mpr (safe good) miss

theorem rare_of_complete (ok : Complete R J hh K e S f A) : Rare R J hh K e S f A := by
  refine ⟨_, Negligible.zero, ?_⟩
  intro z k hk
  apply le_of_eq
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact (ok z k hk).mono fun _ good ↦ (exposed_iff ..).mpr good

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem residual_small (rare : Rare R J hh K e S f A) :
    UniformSmall (Residual.magnitude (residual R J hh K e S f A)) := by
  apply rare.mono
  intro z k _
  have bound := ENNReal.ofReal_le_ofReal
    (gap_le (R z k) (J z k) (f z) (A z) (S z) (hh z) (K z) (e z))
  rw [risk, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at bound
  exact bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
