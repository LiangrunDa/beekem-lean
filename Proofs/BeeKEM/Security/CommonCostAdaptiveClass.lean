module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRepairMain
public import Proofs.BeeKEM.Security.CommonCostSubclass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Class

open IdealSecret Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Route.Meter (RawCert FlexCert)

abbrev Permit (P : Nat → Suite) (m q h L : Nat → Nat) (I : Nat → Type) :=
  ∀ τ, Family P m q h L I τ → (Nat → Nat) → Prop

abbrev RawPermit (P : Nat → Suite) (m q h L : Nat → Nat) :=
  Permit P m q h L (fun _ ↦ Unit)

abbrev FlexPermit (P : Nat → Suite) (m q h L : Nat → Nat) :=
  Permit P m q h L (fun z ↦ Tags (P z) (q z))

variable {P : Nat → Suite} {m q h L bits d : Nat → Nat} {σ τ I : Nat → Type}

def plain (W : RawPermit P m q h L) (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * Wide.budget q z) :=
  fun D V ↦ ∃ τ, ∃ F : Original P m q h L τ, ∃ d, W τ F d ∧ Fast F d ∧
    RawCert (programs (jobs m q L)) (rawCode (jobs m q L) d (engines (repair F d))) Y D V

def derived (W : FlexPermit P m q h L) (Y : FlexPolicy P bits m q σ) :
    _root_.Proofs.BeeKEM.Security.Flex.Machine.Certificate
      P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * Wide.budget q z) :=
  fun D V ↦ ∃ τ, ∃ F : DerivedPlan P m q h L τ, ∃ d, W τ F d ∧ Fast F d ∧
    FlexCert (programs (jobs m q L)) (flexCode (jobs m q L) d (engines (repair F d))) Y D V

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev RawGames (W : RawPermit P m q h L) (Y : RawPolicy P bits m σ)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  Compile.OriginalTests S len (plain W Y) Y.unit e

abbrev FlexGames (W : FlexPermit P m q h L) (Y : FlexPolicy P bits m q σ)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  Compile.DerivedTests S len (derived W Y) Y.unit enc

variable {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

theorem raw_tests {W : RawPermit P m q h L} {Y : RawPolicy P bits m σ}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {F : Original P m q h L τ}
    (games : RawGames W Y S len e) (admit : W τ F d) (fast : Fast F d) :
    RawTests (repair F d) d Y S len e :=
  games.restrict (fun _ _ cert ↦ ⟨τ,F,d,admit,fast,cert⟩)

theorem flex_tests {W : FlexPermit P m q h L} {Y : FlexPolicy P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {F : DerivedPlan P m q h L τ}
    (games : FlexGames W Y S len enc) (admit : W τ F d) (fast : Fast F d) :
    FlexTests (repair F d) d Y S len enc :=
  games.restrict (fun _ _ cert ↦ ⟨τ,F,d,admit,fast,cert⟩)

def Witness (W : Permit P m q h L I) (start : ∀ z, Tags (P z) (q z) → I z)
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q)
    (D : ∀ z, Data (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) : Prop :=
  ∃ τ, ∃ F : Family P m q h L I τ, ∃ d, W τ F d ∧ Fast F d ∧
    Reads F d start S A ∧ One F d start S A D f

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Class
