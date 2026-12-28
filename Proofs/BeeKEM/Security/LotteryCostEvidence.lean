module

public import Proofs.BeeKEM.Security.LotteryCostPinned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret Batch.Path
open Meter.Actor (DerivedCode FlexPrice tagged originals)

abbrev Backends (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  ∀ z, Backend (P z) (m z) (bits z) (q z) (h z)

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {σ : Nat → Type}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

def original (q : Nat → Nat) (A : Meter.Actor.Original P bits m σ) : DerivedCode P bits m q σ :=
  fun z ↦ Meter.Actor.fixed (q z) (A z)

theorem original_price {p : Nat → Nat} {A : Meter.Actor.Original P bits m σ}
    (ok : Meter.Actor.RawPrice q p A) : FlexPrice p (original q A) :=
  fun z ↦ Meter.Actor.fixed_fits (ok z)

structure Ready (B : Backends P bits m q h)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) : Prop where
  implements : ∀ z, Serves (B z) (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
  cost : ∃ u, PolyBound u ∧ ∀ z, Cheap (B z) (u z)

def Limited (A : DerivedCode P bits m q σ) (B : Backends P bits m q h) :=
  ∃ c, PolyBound c ∧ ∀ z k b x y, (run (A z) (B z) k b x y).steps ≤ c z

variable {B : Backends P bits m q h} {A : DerivedCode P bits m q σ}

theorem Ready.limited (ctrl : Ready B hh K e f) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (actor : ∃ p, PolyBound p ∧ FlexPrice p A) :
    Limited A B := by
  obtain ⟨u,pu,service⟩ := ctrl.cost
  obtain ⟨p,pp,cost⟩ := actor
  exact ⟨_, run_poly pm pq ph pp pu, fun z k ↦
    run_steps (A z) (B z) k (ctrl.implements z) (cost z) (service z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

noncomputable def measured (A : DerivedCode P bits m q σ) (B : Backends P bits m q h) :
    Residual.Amount :=
  fun z k ↦ diff (rate (A z) (B z) k (S z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Ready.measured_eq (ctrl : Ready B hh K e f) (A : DerivedCode P bits m q σ) :
    measured S A B = remaining hh K e S f (tagged A) := by
  funext z k
  exact gap_eq (A z) (B z) k (S z) (ctrl.implements z)

theorem Ready.original_eq (ctrl : Ready B hh K e f) (C : Meter.Actor.Original P bits m σ) :
    measured S (original q C) B = remaining (q := q) hh K e S f (fun z _ ↦ originals q C z) :=
  ctrl.measured_eq S (original q C)

open scoped ENNReal
open Residual (magnitude)

variable {S} {d : Nat → Nat} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)} {len : ∀ z, (P z).SK → Nat}

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_measured (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Pins.Few (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) d)
    (games : RawGames (h := h) S len (pinProgram m q d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A)
    (ctrl : Ready B hh K e (fun _ ↦ Data.unchanged)) :
    Limited (original q A) B ∧
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (measured S (original q A) B))) ∧
    Reliable m q h hh K e S (originals q A) := by
  rw [ctrl.original_eq S A]
  refine ⟨ctrl.limited pm pq ph ?_, pin_raw v pm pq ph pd fixed small room ok games base actor⟩
  obtain ⟨p,pp,cost⟩ := actor.2
  exact ⟨p,pp,original_price cost⟩

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_measured (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Pins.Few hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) d)
    (games : FlexGames (h := h) S len (pinProgram m q d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A)
    (ctrl : Ready B hh K e (fun z ↦ Derived.transform (enc z) (decode z))) :
    Limited A B ∧
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (measured S A B))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  rw [ctrl.measured_eq S A]
  exact ⟨ctrl.limited pm pq ph actor.2,
    pin_flex parse v pm pq ph pd fixed small room ok games base actor⟩

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
