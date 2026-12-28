module

public import Proofs.BeeKEM.Security.PhaseCostPruneAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Pack (Feature Online)
open Pack.Meter (Slicer)
open Cost (Tick)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open ByKey.Meter (buildRaw buildFlex buildRaw_steps buildFlex_steps
  buildRaw_cost buildFlex_cost total)

section Start

variable {P : Suite} {W : Type} {n h N Q a u : Nat}

def preRaw {D : Raw.Cells P W n h N Q} (V : Tick (Raw.Machine.Code D)) :
    Raw.Machine.Code D :=
  fun i b ↦
    let c := V.value i b
    { run := fun pool side vs out ↦
        let y := c.run pool side vs out
        ⟨y.value,V.steps+y.steps+8⟩
      correct := c.correct }

def preFlex {D : Flex.Cells P W n h N Q} (V : Tick (Flex.Machine.Code D)) :
    Flex.Machine.Code D :=
  fun i b ↦
    let c := V.value i b
    { run := fun pool side aux vs out ↦
        let y := c.run pool side aux vs out
        ⟨y.value,V.steps+y.steps+8⟩
      correct := c.correct }

theorem preRaw_steps {D : Raw.Cells P W n h N Q} (V : Tick (Raw.Machine.Code D))
    (setup : V.steps ≤ a) (work : Raw.Machine.Limited V.value u) :
    Raw.Machine.Limited (preRaw V) (a+u+8) :=
  fun i b p s v o ↦ Nat.add_le_add_right (Nat.add_le_add setup (work i b p s v o)) _

theorem preFlex_steps {D : Flex.Cells P W n h N Q} (V : Tick (Flex.Machine.Code D))
    (setup : V.steps ≤ a) (work : Flex.Machine.Limited V.value u) :
    Flex.Machine.Limited (preFlex V) (a+u+8) :=
  fun i b p s t v o ↦ Nat.add_le_add_right (Nat.add_le_add setup (work i b p s t v o)) _

end Start

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {F : Fields bits m q N W}
    (R : Schedules J) (V : Programs F) (pos : ∀ z, 0 < B z)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
    (T : DerivedCode P bits m q σ) (a : Notes bits m q N B W)

def rawDevices : Compile.Original.Devices
    (rawTests J F pos hh e fill pad (originals q A) a) :=
  fun z k ↦ preRaw (buildRaw (R z) (assemble V pos a z k (P z) (h z)) k (a z).1
    (hh z) (e z) (fill z) (pad z) (A z) false)

def flexDevices : Flex.Machine.Devices
    (flexTests J F pos hh e fill pad enc (Actor.tagged T) a) :=
  fun z k ↦ preFlex (buildFlex (R z) (lift V pos a z k (P z) (h z)) k (a z).1
    (hh z) (e z) (enc z) (fill z) (pad z) (T z) false)

variable {b u p : Nat → Nat}

def ReadyAt (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k →
  (V z k (a z).1).steps ≤ p z ∧ (V z k (a z).1).value.Within (p z)

def budget (bits m q h N B W b u p : Nat → Nat) :=
  total bits m q h N B b u (toll bits m q N B W p) false

theorem raw_bounded (load : ∀ z, (R z).Within (b z))
    (cheap : ReadyAt V a p) (active : RawPrice q u A) :
    Compile.Original.Bounded (rawDevices R V pos hh e fill pad A a)
      (budget bits m q h N B W b u p) := by
  intro z k hk
  obtain ⟨start,step⟩ := cheap z k hk
  exact preRaw_steps _
    (buildRaw_steps _ _ _ _ _ _ _ _ _ _ (load z)
      (load_steps (p := p) V pos a z k (P z) (h z) start))
    (buildRaw_cost _ _ _ _ _ _ _ _ _ _ (online_within _ _ _ _ _ step) (active z))

theorem flex_bounded (load : ∀ z, (R z).Within (b z))
    (cheap : ReadyAt V a p) (active : FlexPrice u T) :
    Flex.Machine.Bounded (flexDevices R V pos hh e enc fill pad T a)
      (budget bits m q h N B W b u p) := by
  intro z k hk
  obtain ⟨start,step⟩ := cheap z k hk
  exact preFlex_steps _
    (buildFlex_steps _ _ _ _ _ _ _ _ _ _ _ (load z)
      (load_steps (p := p) V pos a z k (P z) (h z) start))
    (buildFlex_cost _ _ _ _ _ _ _ _ _ _ _
      (Builder.constant_within (online_within _ _ _ _ _ step)) (active z))

theorem budget_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pN : PolyBound N) (pB : PolyBound B) (pW : PolyBound W)
    (pb : PolyBound b) (pu : PolyBound u) (pp : PolyBound p) :
    PolyBound (budget bits m q h N B W b u p) :=
  ByKey.Meter.total_poly false pn pm pq ph pN.clog_two pB pb pu
    (toll_poly pn pm pq pN pB pW pp)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter
