module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderFamily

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

variable {p : Flags m} {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}

theorem Flex.focus (ok : Flex p T) (d : Target.Selectors m q) :
    Flex p (Route.flex (Target.routes P bits m q) d (Target.marked T)) := by
  intro z i tags
  rw [Route.flex_player,Target.marked,Route.flex_player]
  exact ((ok z i tags).trim _ _).trim _ _

theorem Raw.focus (ok : Raw p q A) (d : Target.Selectors m q) :
    Raw p q (Route.raw (Target.routes P bits m q) d q (Target.active q A)) := by
  intro z i
  rw [Route.raw_player,Target.active,Route.raw_player]
  exact ((ok z i).trim _ _).trim _ _

theorem flex_fast_at (pb : PolyBound bits) (pq : PolyBound q) (pr : PolyBound r)
    (fee : FlexFast T) (k : Nat) : FlexFast (Single.flex T k) := by
  obtain ⟨⟨v,pv,init⟩,u,pu,steps⟩ := Single.flex_ready T pb pq pr fee
  exact ⟨⟨v,pv,init k⟩,u,pu,steps k⟩

theorem raw_fast_at (pb : PolyBound bits) (pq : PolyBound q) (pr : PolyBound r)
    (fee : RawFast q A) (k : Nat) : RawFast q (Single.raw q A k) := by
  obtain ⟨⟨v,pv,init⟩,u,pu,steps⟩ := Single.raw_ready A pb pq pr fee
  exact ⟨⟨v,pv,init k⟩,u,pu,steps k⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
