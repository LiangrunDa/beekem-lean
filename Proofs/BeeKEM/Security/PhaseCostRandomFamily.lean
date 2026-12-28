module

public import Proofs.BeeKEM.Security.PhaseCostRandomBit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)
open Grouped.Meter (Schedules Timely)
open ByKey (Audit)
open Phase.Auto (Cuts)

open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps work work_poly)
open ByKey.Meter (buildRaw buildFlex buildRaw_cost buildFlex_cost buildRaw_steps buildFlex_steps)
open Grouped.Meter (start start_poly)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B w b u v r : Nat → Nat}
    {C : Nat → Audit bits q N} {both : Bool}
    {J : Cuts q N} (R : Schedules J)

abbrev RawGenerators (w : Nat → Nat) (U : Nat → ByKey.Original P bits m q h N B) :=
  ∀ z k (i : Fin (w z)) d, Tick (Routine (U i.val z k d))

abbrev FlexGenerators (w : Nat → Nat) (F : Nat → ByKey.Tagged P bits m q h N B) :=
  ∀ z k (i : Fin (w z)) d, Tick (Builder (F i.val z k d))

variable {U : Nat → ByKey.Original P bits m q h N B} (V : RawGenerators w U)
    {F : Nat → ByKey.Tagged P bits m q h N B} (Z : FlexGenerators w F)

def RawWithin (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i d, (V z k i d).steps ≤ v z ∧ (V z k i d).value.Within (v z)

def FlexWithin (v : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i d, (Z z k i d).steps ≤ v z ∧ Builder.Within (Z z k i d).value (v z)

def RawFast : Prop := ∃ v, PolyBound v ∧ RawWithin V v

def FlexFast : Prop := ∃ v, PolyBound v ∧ FlexWithin Z v

def lifted : FlexGenerators w (fun i ↦ ByKey.lift (U i)) :=
  fun z k i d ↦
    let y := V z k i d
    ⟨Builder.constant y.value,y.steps⟩

theorem lifted_fast (fast : RawFast V) : FlexFast (lifted V) := by
  obtain ⟨p,pp,fee⟩ := fast
  exact ⟨p,pp,fun z k hk i d ↦ ⟨(fee z k hk i d).1,
    Builder.constant_within (fee z k hk i d).2⟩⟩

variable (X : Mode w C both) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
    (T : DerivedCode P bits m q σ) (probe : Bool) (allow : probe = true → both = true)

def rawDevices : Compile.Original.Devices
    (raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad (originals q A)) probe) :=
  fun z k ↦ rawCollect fun i : Fin (w z) ↦
    ⟨rawCollect (fun d ↦ gateRaw (X.read probe z k i d) probe
      (X.correct probe allow z k i d) (buildRaw (R z) (V z k i d) k d (hh z) (e z)
        (fill z) (pad z) (A z) probe)),sampleCost (w z)⟩

def flexDevices : Flex.Machine.Devices
    (flex w (fun i ↦ Audit.flexTests J (C i) (F i) hh e enc fill pad (Actor.tagged T)) probe) :=
  fun z k ↦ flexCollect fun i : Fin (w z) ↦
    ⟨flexCollect (fun d ↦ gateFlex (X.read probe z k i d) probe
      (X.correct probe allow z k i d) (buildFlex (R z) (Z z k i d) k d (hh z) (e z)
        (enc z) (fill z) (pad z) (T z) probe)),sampleCost (w z)⟩

def total (bits m q h N B w b u v r : Nat → Nat) (probe : Bool) := fun z ↦
  sampleCost (w z) +
    (start (bits z) (N z) (q z) (b z) (v z) + r z + 5 +
      Pack.Keyed.Meter.cost (bits z) (m z) (q z) (h z) (B z) (v z) (work q u z) probe + 8) + 8

theorem raw_bounded (table : ∀ z, (R z).Within (b z))
    (cheap : RawWithin V v) (check : X.Within r) (active : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices R V X hh e fill pad A probe allow)
      (total bits m q h N B w b u v r probe) := by
  intro z k hk
  apply rawCollect_steps
  · intro i
    exact le_rfl
  · intro i
    dsimp only
    apply rawCollect_steps (d := N z * 2^(bits z * (q z+1))) (L := B z) (Q := q z+1)
    · intro d
      exact Nat.add_le_add_right (Nat.add_le_add
        (buildRaw_steps _ _ _ _ _ _ _ _ _ _ (table z) (cheap z k hk i d).1)
        (X.steps probe allow check z k hk i d)) 5
    · intro d
      exact gateRaw_cost _ _ _ _ (buildRaw_cost _ _ _ _ _ _ _ _ _ _ (cheap z k hk i d).2 (active z))

theorem flex_bounded (table : ∀ z, (R z).Within (b z))
    (cheap : FlexWithin Z v) (check : X.Within r) (active : FlexPrice u T) :
    Flex.Machine.Bounded (flexDevices R Z X hh e enc fill pad T probe allow)
      (total bits m q h N B w b u v r probe) := by
  intro z k hk
  apply flexCollect_steps
  · intro i
    exact le_rfl
  · intro i
    dsimp only
    apply flexCollect_steps (d := N z * 2^(bits z * (q z+1))) (L := B z) (Q := q z+1)
    · intro d
      exact Nat.add_le_add_right (Nat.add_le_add
        (buildFlex_steps _ _ _ _ _ _ _ _ _ _ _ (table z) (cheap z k hk i d).1)
        (X.steps probe allow check z k hk i d)) 5
    · intro d
      exact gateFlex_cost _ _ _ _ (buildFlex_cost _ _ _ _ _ _ _ _ _ _ _ (cheap z k hk i d).2 (active z))

theorem total_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pN : Short N) (pB : PolyBound B) (pw : Short w)
    (pb : PolyBound b) (pu : PolyBound u) (pv : PolyBound v) (pr : PolyBound r) :
    PolyBound (total bits m q h N B w b u v r probe) :=
  let setup := ((start_poly pn pN pq pb pv).add pr).add (PolyBound.const 5)
  let charge := Pack.Keyed.Meter.cost_poly probe pn pm pq ph pB pv (work_poly pq pu)
  ((sample_poly pw).add ((setup.add charge).add (PolyBound.const 8))).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter
