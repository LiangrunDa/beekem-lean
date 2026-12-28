module

public import Proofs.BeeKEM.Security.CommonCostProgram
public import Proofs.BeeKEM.Security.LotteryCostPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory IdealSecret
open Lottery (Short)
open Lottery.AddressSampler (finite finite_prod finite_draw finite_preserving)
open Meter.Actor (DerivedCode originals tagged RawPrice FlexPrice)

section Draw

variable {L q h : Nat}

abbrev Tape (L q h : Nat) := (Fin L × Slot q) × Fin (2*h)

def sample (x : Tape L q h) : Cost.Tick (Nat × Nat) :=
  ⟨((finProdFinEquiv x.1).val,x.2.val),8⟩

theorem sample_law (hL : 0 < L) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (sample x).value)
      (((finite (Fin L)).prod (finite (Slot q))).prod (finite (Fin (2*h))))
      (Averaging.draw (L*(q+1)) h) := by
  rw [finite_prod, finite_prod]
  exact (finite_draw (Nat.mul_pos hL (Nat.succ_pos q)) hh).comp
    (finite_preserving (finProdFinEquiv.prodCongr (Equiv.refl _)))

theorem sampled {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (hL : 0 < L) (hh : 0 < h) {F : (Nat × Nat) × Ω → Bool} (meas : Measurable F) :
    ((finite (Tape L q h)).prod μ).real {x | F ((sample x.1).value,x.2) = true} =
      ((Averaging.draw (L*(q+1)) h).prod μ).real {x | F x = true} := by
  have law := sample_law (q := q) hL hh
  rw [finite_prod, finite_prod] at law
  exact (law.prod (MeasurePreserving.id μ)).measureReal_preimage
    (meas (measurableSet_singleton true)).nullMeasurableSet

end Draw

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q p u unit : Nat → Nat}

namespace Original

abbrev Devices (D : Direct.Plans P W n h N Q) := ∀ z k, Raw.Machine.Code (D z k)
abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ D : Direct.Plans P W n h N Q, Devices D → Prop

variable {D : Direct.Plans P W n h N Q} (V : Devices D) (unit : Nat → Nat)

def Bounded (p : Nat → Nat) := ∀ z k, 1 ≤ k → Raw.Machine.Limited (V z k) (p z)

def OneTimed := ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → Raw.Machine.OneTime (V z k) (unit z+1) (b z)

def SingleTimed :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → Raw.Machine.SingleTime (V z k) (unit z+1) (b z)

def OutputTimed :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → Raw.Machine.OutTime (Raw.Machine.out (V z k)) (unit z+1) (b z)

variable {V unit}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (price : Bounded V p) : OneTimed V unit ∧ SingleTimed V unit ∧ OutputTimed V unit := by
  have base := Raw.Machine.limit_poly ph pn pp
  have fee := pu.add (PolyBound.const 1)
  have key := (base.add (Oracle.OneKey.Meter.overhead_poly pn)).mul fee
  have enc := (base.add (Oracle.Single.Meter.overhead_poly pn)).mul fee
  exact ⟨⟨_,key,fun z k pos ↦ Raw.Machine.one_time (V z k) (price z k pos) _⟩,
    ⟨_,enc,fun z k pos ↦ (Raw.Machine.oracle_time (V z k) (price z k pos) _).2⟩,
    ⟨_,base.mul fee,fun z k pos ↦ (Raw.Machine.time (price z k pos) _).2.2⟩⟩

end Original

namespace TaggedCost

variable {D : Flex.Plans P W n h N Q} (V : Flex.Machine.Devices D) (unit : Nat → Nat)

def OneTimed := ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → Flex.Machine.OneTime (V z k) (unit z+1) (b z)

def SingleTimed :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → Flex.Machine.SingleTime (V z k) (unit z+1) (b z)

variable {V unit}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (price : Flex.Machine.Bounded V p) : OneTimed V unit ∧ SingleTimed V unit := by
  have base := Flex.Machine.limit_poly ph pn pp
  have fee := pu.add (PolyBound.const 1)
  have key := (base.add (Oracle.OneKey.Meter.overhead_poly (pn.add (PolyBound.const 1)))).mul fee
  have enc := (base.add (Oracle.Single.Meter.overhead_poly pn)).mul fee
  exact ⟨⟨_,key,fun z k pos ↦ Flex.Machine.one_time (V z k) (price z k pos) _⟩,
    ⟨_,enc,fun z k pos ↦ (Flex.Machine.oracle_time (V z k) (price z k pos) _).2⟩⟩

end TaggedCost

variable {m q bits L M : Nat → Nat} {σ : Nat → Type} {J : Series m q L M}

abbrev Engine (J : Series m q L M) := ∀ z k, Program (J z k)

namespace Engine

variable (V : Engine J) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → (V z k).Within (p z)

abbrev cost (m q h p u : Nat → Nat) :=
  fun z ↦ Program.bound (q z) (h z) (sizes m q h z) (p z) (u z)

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound u) : PolyBound (cost m q h p u) :=
  Program.bound_poly pq ph (sizes_poly pm pq ph) pp pu

def rawDevices : Original.Devices (rawPlans J hh e fill (originals q A) pad) :=
  fun z k ↦ (V z k).raw (hh z) (fill z) (pad z) (e z) (A z)

def flexDevices : Flex.Machine.Devices (flexPlans J hh enc fill (tagged B) pad) :=
  fun z k ↦ (V z k).flex (hh z) (fill z) (B z) (pad z) (enc z)

theorem raw_bounded (limit : Bounded V p) (price : RawPrice q u A) :
    Original.Bounded (rawDevices V hh e fill A pad) (cost m q h p u) :=
  fun z k pos ↦ (V z k).rawLimited (hh z) (fill z) (pad z) (e z) (A z) (limit z k pos) (price z)

theorem flex_bounded (limit : Bounded V p) (price : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices V hh enc fill B pad) (cost m q h p u) :=
  fun z k pos ↦ (V z k).flexLimited (hh z) (fill z) (B z) (pad z) (enc z) (limit z k pos) (price z)

end Engine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
