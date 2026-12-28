module

public import Proofs.BeeKEM.Security.PhaseCostByKeyStage
public import Proofs.BeeKEM.Security.PhaseCostGroupedFamily
public import Proofs.BeeKEM.Security.PhaseByKeyScheme

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Phase.Meter (Schedule work work_poly rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Grouped.Meter (Schedules Timely start start_poly)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B b u v : Nat → Nat}

abbrev RawGenerators (U : Original P bits m q h N B) :=
  ∀ z k d, Tick (Routine (U z k d))

abbrev FlexGenerators (F : Tagged P bits m q h N B) :=
  ∀ z k d, Tick (Builder (F z k d))

variable {J : Cuts q N} (R : Schedules J) {U : Original P bits m q h N B} (V : RawGenerators U)
    {F : Tagged P bits m q h N B} (Z : FlexGenerators F)

def RawWithin (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (V z k d).steps ≤ v z ∧ (V z k d).value.Within (v z)

def FlexWithin (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (Z z k d).steps ≤ v z ∧ Builder.Within (Z z k d).value (v z)

def RawFast : Prop := ∃ v, PolyBound v ∧ RawWithin V v

def FlexFast : Prop := ∃ v, PolyBound v ∧ FlexWithin Z v

def lifted : FlexGenerators (ByKey.lift U) :=
  fun z k d ↦
    let y := V z k d
    ⟨Builder.constant y.value,y.steps⟩

theorem lifted_fast (fast : RawFast V) : FlexFast (lifted V) := by
  obtain ⟨p,pp,cheap⟩ := fast
  exact ⟨p,pp,fun z k hk d ↦ ⟨(cheap z k hk d).1,
    Builder.constant_within (cheap z k hk d).2⟩⟩

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
    (T : DerivedCode P bits m q σ) (coverage : Bool)

def rawDevices : Compile.Original.Devices
    (rawTests J U hh e fill pad (originals q A) coverage) :=
  fun z k ↦ rawCollect fun d ↦ buildRaw (R z) (V z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage

def flexDevices : Flex.Machine.Devices (flexTests J F hh e enc fill pad (Actor.tagged T) coverage) :=
  fun z k ↦ flexCollect fun d ↦ buildFlex (R z) (Z z k d) k d (hh z) (e z) (enc z)
    (fill z) (pad z) (T z) coverage

def total (bits m q h N B b u v : Nat → Nat) (coverage : Bool) := fun z ↦
  start (bits z) (N z) (q z) (b z) (v z) +
    Pack.Keyed.Meter.cost (bits z) (m z) (q z) (h z) (B z) (v z) (work q u z) coverage + 8

theorem raw_bounded (load : ∀ z, (R z).Within (b z)) (cheap : RawWithin V v)
    (active : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices R V hh e fill pad A coverage)
      (total bits m q h N B b u v coverage) := by
  intro z k hk
  exact rawCollect_steps (fun d ↦ buildRaw (R z) (V z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage)
    (fun d ↦ buildRaw_steps _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildRaw_cost _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem flex_bounded (load : ∀ z, (R z).Within (b z)) (cheap : FlexWithin Z v)
    (active : FlexPrice u T) :
    Flex.Machine.Bounded (flexDevices R Z hh e enc fill pad T coverage)
      (total bits m q h N B b u v coverage) := by
  intro z k hk
  exact flexCollect_steps (fun d ↦ buildFlex (R z) (Z z k d) k d (hh z) (e z) (enc z)
    (fill z) (pad z) (T z) coverage)
    (fun d ↦ buildFlex_steps _ _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildFlex_cost _ _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem total_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pN : Short N) (pB : PolyBound B)
    (pb : PolyBound b) (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (total bits m q h N B b u v coverage) :=
  let setup := start_poly pn pN pq pb pv
  let charge := Pack.Keyed.Meter.cost_poly coverage pn pm pq ph pB pv (work_poly pq pu)
  (setup.add charge).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
