module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace OriginalBudget

open Phase.Private.Window
variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

def Closed (B : Policies.Rules m q) := ∀ z k, Native.Closed (B.entry z k)

def passes (pm : PolyBound m) (pq : PolyBound q) (B : Policies.Rules m q) : Spot.Test m q where
  run z k t :=
    let data := Adaptive.table (B.entry z k) t (B.read z k)
    let gate := Native.check data.value (Varying.positive q z) k t
    ⟨gate.value,data.steps + gate.steps + 2⟩
  cheap := by
    obtain ⟨u,pu,fee⟩ := B.fee
    have slot := (pu.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
    have tab := (B.poly.mul slot).add (PolyBound.const 2)
    have sel := Native.fee_poly pm pq (poly_height pq) B.poly
    refine ⟨_,(tab.add sel).add (PolyBound.const 2),?_⟩
    intro z k pos t len views
    apply Nat.add_le_add_right _ 2
    exact Nat.add_le_add (Cost.Path.table_steps fun j ↦
      Nat.add_le_add_right (fee z k pos j t len views) _) (Native.check_steps _ _ _ _ len views)

def checkAll (pm : PolyBound m) (pq : PolyBound q) (closed : Closed B) : Transfer.Condition m q where
  rule z k := ⟨Native.All (B.entry z k) (Varying.positive q z) k,
    fun sim yes ↦ Native.All.moves (closed z k) sim yes⟩
  test := passes pm pq B
  eval z k t := by
    simp only [passes,Adaptive.table_value]
    exact Native.checked _ _ _ _

def missing (B : Policies.Rules m q) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧
    ¬ ∃ a, Covers ((B.entry z k a).atLog t) (Varying.positive q z) k i t

theorem excluded (pm : PolyBound m) (pq : PolyBound q) (closed : Closed B) :
    Transfer.excluded (checkAll pm pq closed) = Many.someSlot (missing B) := by
  funext z k t
  apply propext
  change Game.Accept k true t ∧ ¬ Native.All (B.entry z k) (Varying.positive q z) k t ↔ _
  simp only [Native.All,Many.someSlot,missing,Screen.Accept,not_forall]
  exact ⟨fun ⟨ok,i,mark,yes,no⟩ ↦ ⟨i,⟨ok,mark⟩,yes,no⟩,
    fun ⟨i,⟨ok,mark⟩,yes,no⟩ ↦ ⟨ok,i,mark,yes,no⟩⟩

def single (B : Policies.Rules m q) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ missing B z k (d z).2.2.1 t

theorem same (B : Policies.Rules m q) (d : Target.Selectors m q) :
    RealIff q (B.missed d) (single B d) := by
  intro z k _ _ t run
  exact ⟨fun ⟨hit,no⟩ ↦ ⟨hit,Native.present_of_hit run hit,no⟩,fun ⟨hit,_,no⟩ ↦ ⟨hit,no⟩⟩

end OriginalBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
