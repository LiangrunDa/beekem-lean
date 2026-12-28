module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestRepeat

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

def common (u v : Test m q) : Many.Test m q :=
  missed (fun z k p i t ↦ u z k p i t ∧ v z k p i t)

variable {p i : Slot (q z)} {t : Transcript (User (m z))}

theorem once (u : Test m q) (hit : Screen.Marked i.val (record p.val t)) :
    missed u z k i (record p.val t) ↔ u z k p i (record p.val t) := by
  constructor
  · rintro ⟨j,mark,bad⟩
    obtain ⟨eq,same⟩ := Survives.Position.nested mark
    rw [same,Fin.ext eq] at bad
    exact bad
  intro bad
  exact ⟨p,by rwa [Survives.Position.repeat_record],by rwa [Survives.Position.repeat_record]⟩

theorem common_eq (u v : Test m q) :
    Transfer.perRequest (Transfer.meet (missed u) (missed v)) = common u v := by
  funext z k i t
  apply propext
  refine exists_congr fun p ↦ and_congr_right fun hit ↦ ?_
  exact and_congr (once u hit) (once v hit)

theorem common_sub (u v : Test m q) (bad : common u v z k i t) :
    Transfer.meet (missed u) (missed v) z k i t := by
  obtain ⟨p,hit,left,right⟩ := bad
  exact ⟨⟨p,hit,left⟩,p,hit,right⟩

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
