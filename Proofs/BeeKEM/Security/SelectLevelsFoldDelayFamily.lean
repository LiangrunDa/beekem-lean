module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayRate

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

def FlexRoom (d : Target.Selectors m q) (T : Tagged P bits m q σ (fun _ ↦ 0)) :=
  ∀ z j ids y, Delay.Room (d z) 0 (none,∅) (flexPlayer T j z ids y)

def RawRoom (d : Target.Selectors m q) (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)) :=
  ∀ z j y, Delay.Room (d z) 0 (none,∅) (rawPlayer q A j z y)

def tagged (d : Target.Selectors m q) (T : Tagged P bits m q σ (fun _ ↦ 0)) :
    Tagged P bits m q (fun z ↦ Nat × σ z) (fun _ ↦ 0) :=
  fun z j ↦ ⟨fun ids ↦
    let a := (T z j).value ids
    ⟨Delay.machine (d z).2.2.2.val a.value,a.steps+3⟩,(T z j).steps+4⟩

def original (d : Target.Selectors m q) (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)) :
    Phase.Private.Original P bits m (fun z ↦ Nat × σ z) (fun _ ↦ 0) :=
  fun z j ↦ ⟨Delay.machine (d z).2.2.2.val (A z j).value,(A z j).steps+4⟩

theorem flex_fast (ok : FlexFast T) (d : Target.Selectors m q) : FlexFast (tagged d T) := by
  obtain ⟨⟨_,pp,start⟩,_,pu,old⟩ := ok
  refine ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,(pu.add pu).add (PolyBound.const 8),fun z j ids ↦ ?_⟩
  obtain ⟨price,lim⟩ := old z j ids
  exact ⟨(Nat.add_le_add_right price 3).trans (by omega),Delay.within lim _⟩

theorem raw_fast (ok : RawFast q A) (d : Target.Selectors m q) : RawFast q (original d A) := by
  obtain ⟨⟨_,pp,start⟩,_,pu,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,(pu.add pu).add (PolyBound.const 8),fun z j ↦ Delay.within (old z j) _⟩

theorem flex_player (ok : FlexRoom d T) (j z : Nat) :
    flexPlayer (tagged d T) j z = fun ids ↦ Delay.player (d z).2.2.2.val (flexPlayer T j z ids) :=
  funext fun ids ↦ Delay.realize (d z) ((fix T j z) ids).value (ok z j ids)

theorem raw_player (ok : RawRoom d A) (j z : Nat) :
    rawPlayer q (original d A) j z = Delay.player (d z).2.2.2.val (rawPlayer q A j z) :=
  Delay.realize (d z) (fix A j z) (ok z j)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
