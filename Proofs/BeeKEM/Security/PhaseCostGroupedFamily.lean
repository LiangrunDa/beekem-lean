module

public import Proofs.BeeKEM.Security.PhaseCostGroupedStage
public import Proofs.BeeKEM.Security.PhaseGroupedScheme

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Meter (UnitCode)
open Cost (Tick)
open Lottery (Short)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Phase.Meter (Schedule work work_poly rawCollect flexCollect rawCollect_steps flexCollect_steps)

abbrev Generators {bits m q N B : Nat → Nat} (U : Scheme bits m q N B) :=
  ∀ z k d, Tick (UnitCode (U z k d))

abbrev Schedules {q N : Nat → Nat} (J : Cuts q N) := ∀ z, Schedule (J z)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B b u v : Nat → Nat}
    {J : Cuts q N} (R : Schedules J) {U : Scheme bits m q N B} (V : Generators U)

def Within (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (V z k d).steps ≤ v z ∧ (V z k d).value.Within (v z)

def Fast : Prop := ∃ v, PolyBound v ∧ Within V v

def Timely : Prop := ∃ b, PolyBound b ∧ ∀ z, (R z).Within (b z)

theorem singles_timely (q : Nat → Nat) :
    Timely (J := fun z ↦ Partition.singles (q z)) (fun z ↦ Phase.Meter.singles (q z)) :=
  ⟨_,PolyBound.const 4,fun z ↦ Phase.Meter.singles_within (q z)⟩

theorem whole_timely (q : Nat → Nat) :
    Timely (J := fun z ↦ Partition.whole (q z+1)) (fun z ↦ Phase.Meter.whole (q z+1)) :=
  ⟨_,PolyBound.const 2,fun z ↦ Phase.Meter.whole_within (q z+1)⟩

variable (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
    (T : DerivedCode P bits m q σ) (coverage : Bool)

def rawDevices : Compile.Original.Devices
    (rawTests J U hh e fill pad (originals q A) coverage) :=
  fun z k ↦ rawCollect fun d ↦ buildRaw (R z) (V z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage

def flexDevices : Flex.Machine.Devices (flexTests J U hh e enc fill pad (Actor.tagged T) coverage) :=
  fun z k ↦ flexCollect fun d ↦ buildFlex (R z) (V z k d) k d (hh z) (e z) (enc z)
    (fill z) (pad z) (T z) coverage

def total (bits m q h N B b u v : Nat → Nat) (coverage : Bool) := fun z ↦
  start (bits z) (N z) (q z) (b z) (v z) +
    UnitCode.cost (bits z) (m z) (q z) (h z) (B z) (v z) (work q u z) coverage + 8

theorem raw_bounded (load : ∀ z, (R z).Within (b z)) (cheap : Within V v)
    (active : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices R V hh e fill pad A coverage)
      (total bits m q h N B b u v coverage) := by
  intro z k hk
  exact rawCollect_steps (fun d ↦ buildRaw (R z) (V z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage)
    (fun d ↦ buildRaw_steps _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildRaw_cost _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem flex_bounded (load : ∀ z, (R z).Within (b z)) (cheap : Within V v)
    (active : FlexPrice u T) :
    Flex.Machine.Bounded (flexDevices R V hh e enc fill pad T coverage)
      (total bits m q h N B b u v coverage) := by
  intro z k hk
  exact flexCollect_steps (fun d ↦ buildFlex (R z) (V z k d) k d (hh z) (e z) (enc z)
    (fill z) (pad z) (T z) coverage)
    (fun d ↦ buildFlex_steps _ _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildFlex_cost _ _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem total_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pN : Short N) (pB : PolyBound B)
    (pb : PolyBound b) (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (total bits m q h N B b u v coverage) :=
  let setup := start_poly pn pN pq pb pv
  let charge := UnitCode.cost_poly pn pm pq ph pB pv (work_poly pq pu) coverage
  (setup.add charge).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter
