module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShape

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Shape

open Native
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size z := Cuts.boardFee (m z) (q z)
  poly :=
    let a := pm.add (PolyBound.const 2)
    let b := pq.add (PolyBound.const 2)
    ((a.mul a).mul b).mul b
  part z k i t := encode (m z) (q z) (tuple (Cuts.read (Varying.positive q z) k i t).value)
  code z k := ⟨fun i t ↦
    let r := Cuts.read (Varying.positive q z) k i t
    ⟨encode (m z) (q z) (tuple r.value),r.steps + Cuts.boardFee (m z) (q z) + 24*(m z+q z+4)^2⟩,
    fun _ _ ↦ rfl⟩
  time := ⟨_,Cuts.gate_poly pm pq (poly_height pq),fun z k _ i t len views ↦
    Nat.add_le_add_right (Nat.add_le_add_right
      (Cuts.read_steps (Varying.positive q z) k i t len views) _) _⟩

def decode (j : Pinned.Choice (groups pm pq)) : Profile m q :=
  fun z ↦ (encode (m z) (q z)).symm (j z)

def division : Transfer.Division (fullCheck pm pq) where
  groups := groups pm pq
  part j := exactly pm pq (always (decode pm pq j))
  sound := by
    intro j d z k _ _ t one ok chosen i ask pres
    obtain ⟨_,_,hit⟩ := ask.1
    have slot : i = (d z).2.2.1 := Fin.ext (Nat.succ.inj (one.index hit).2.2)
    change encode (m z) (q z)
      (tuple (Cuts.read (Varying.positive q z) k (d z).2.2.1 t).value) = j z at chosen
    rw [← slot,Pricing.read _ pres] at chosen
    refine ⟨(ok i ask pres).1,decide_eq_true ?_⟩
    exact congrArg some ((encode (m z) (q z)).eq_symm_apply.mpr chosen)

end Shape

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
