module

public import Proofs.BeeKEM.Security.PhaseCostAutoStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Kit)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Meter (Schedule work work_poly rawCollect flexCollect rawCollect_steps flexCollect_steps)
open Lottery (Short)
open Cost (Tick)

abbrev Kits (P : Nat → Suite) (X I : Nat → Type) (bits m q N L : Nat → Nat) :=
  ∀ z : Nat, Nat → Seed (bits z) (N z) (q z+1) →
    Tick (Kit (P z) (bits z) (m z) (q z) (L z) (X z) (I z))

abbrev PlainKit (P : Nat → Suite) (X : Nat → Type) :=
  Kits P X (fun _ ↦ Unit)

abbrev TaggedKit (P : Nat → Suite) (X : Nat → Type) (bits m q : Nat → Nat) :=
  Kits P X (fun z ↦ Tags (P z) (q z)) bits m q

abbrev Schedules {q N : Nat → Nat} (J : Cuts q N) := ∀ z, Schedule (J z)

variable {P : Nat → Suite} {X I σ : Nat → Type} {bits m q h N L b u v : Nat → Nat}
    (F : Kits P X I bits m q N L) {J : Cuts q N} (R : Schedules J)

def scheme : Scheme P X I bits m q N L where
  menu z k d := (F z k d).value.menu
  initial z k d := (F z k d).value.initial
  look z k d := (F z k d).value.look

def Within (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, (F z k d).steps ≤ v z ∧ (F z k d).value.Within (v z)

def Fast : Prop := ∃ v, PolyBound v ∧ Within F v

def Timely : Prop := ∃ b, PolyBound b ∧ ∀ z, (R z).Within (b z)

def constant (N : Nat → Nat) (V : Prefix.Auto.Meter.Kits P X I bits m q L) :
    Kits P X I bits m q N L :=
  fun z k _ ↦ ⟨V z k,0⟩

theorem constant_fast (N : Nat → Nat) {V : Prefix.Auto.Meter.Kits P X I bits m q L}
    (cheap : Prefix.Auto.Meter.Fast V) : Fast (constant N V) := by
  obtain ⟨v,pv,limit⟩ := cheap
  exact ⟨v,pv,fun z k hk _ ↦ ⟨Nat.zero_le _,limit z k hk⟩⟩

theorem singles_timely (q : Nat → Nat) :
    Timely (J := fun z ↦ Partition.singles (q z)) (fun z ↦ Phase.Meter.singles (q z)) :=
  ⟨_,PolyBound.const 4,fun z ↦ Phase.Meter.singles_within (q z)⟩

theorem whole_timely (q : Nat → Nat) :
    Timely (J := fun z ↦ Partition.whole (q z+1)) (fun z ↦ Phase.Meter.whole (q z+1)) :=
  ⟨_,PolyBound.const 2,fun z ↦ Phase.Meter.whole_within (q z+1)⟩

variable (U : PlainKit P X bits m q N L) (V : TaggedKit P X bits m q N L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
    (B : DerivedCode P bits m q σ) (coverage : Bool)

def rawDevices : Compile.Original.Devices
    (rawTests J (scheme U) hh e fill pad (originals q A) coverage) :=
  fun z k ↦ rawCollect fun d ↦ buildRaw (R z) (U z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage

def flexDevices : Flex.Machine.Devices
    (flexTests J (scheme V) hh enc fill pad (Actor.tagged B) coverage) :=
  fun z k ↦ flexCollect fun d ↦ buildFlex (R z) (V z k d) k d (hh z) (enc z) (fill z)
    (pad z) (B z) coverage

def total (bits m q h N L b r u v : Nat → Nat) (coverage : Bool) := fun z ↦
  start (bits z) (N z) (q z) (b z) (v z) +
    charge (m z) (q z) (h z) (maskCost (m z) (q z) (L z) (v z)) (r z) (work q u z) coverage + 8

def plainTime (m q h L u v : Nat → Nat) :=
  fun z ↦ Kit.cost (m z) (q z) (h z) (L z) (work q u z) (v z)

def tagTime (m q h L u v : Nat → Nat) :=
  fun z ↦ Kit.taggedCost (m z) (q z) (h z) (L z) (work q u z) (v z)

theorem raw_bounded (load : ∀ z, (R z).Within (b z)) (cheap : Within U v)
    (active : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices R U hh e fill pad A coverage)
      (total bits m q h N L b (plainTime m q h L u v) u v coverage) := by
  intro z k hk
  exact rawCollect_steps (fun d ↦ buildRaw (R z) (U z k d) k d (hh z) (e z) (fill z)
    (pad z) (A z) coverage)
    (fun d ↦ buildRaw_steps _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildRaw_cost _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem flex_bounded (load : ∀ z, (R z).Within (b z)) (cheap : Within V v)
    (active : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices R V hh enc fill pad B coverage)
      (total bits m q h N L b (tagTime m q h L u v) u v coverage) := by
  intro z k hk
  exact flexCollect_steps (fun d ↦ buildFlex (R z) (V z k d) k d (hh z) (enc z) (fill z)
    (pad z) (B z) coverage)
    (fun d ↦ buildFlex_steps _ _ _ _ _ _ _ _ _ _ (load z) (cheap z k hk d).1)
    (fun d ↦ buildFlex_cost _ _ _ _ _ _ _ _ _ _ (cheap z k hk d).2 (active z))

theorem total_poly {r : Nat → Nat} (pn : PolyBound bits) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pN : Short N) (pl : PolyBound L)
    (pb : PolyBound b) (pr : PolyBound r) (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (total bits m q h N L b r u v coverage) :=
  let setup := start_poly pn pN pq pb pv
  let charge' := charge_poly pm pq ph (mask_poly pm pq pl pv) pr (work_poly pq pu) coverage
  (setup.add charge').add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
