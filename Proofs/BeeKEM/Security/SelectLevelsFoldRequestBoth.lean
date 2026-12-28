module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestCommon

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

variable (pq : PolyBound q) (C F : Check m q)

def both : Transfer.Condition m q :=
  Transfer.each pq (Transfer.together pq (condition pq C) (condition pq F))

theorem both_excluded :
    Transfer.excluded (both pq C F) = Many.someSlot (common C.bad F.bad) := by
  funext z k t
  apply propext
  rw [← common_eq]
  let D := Transfer.together pq (condition pq C) (condition pq F)
  change Game.Accept k true t ∧
    ¬ (∀ p : Slot (q z), (D.rule z k).holds (record p.val t)) ↔ _
  rw [not_forall]
  constructor
  · rintro ⟨hit,p,no⟩
    obtain ⟨i,yes,miss⟩ :=
      (Transfer.together_iff pq (report pq C) (report pq F) _ _ _).mp no
    exact ⟨i,⟨hit,(Survives.Position.follows p.val t).asked i.val yes⟩,p,yes,miss⟩
  rintro ⟨i,⟨hit,_⟩,p,yes,miss⟩
  exact ⟨hit,p,(Transfer.together_iff pq (report pq C) (report pq F) _ _ _).mpr ⟨i,yes,miss⟩⟩

theorem both_include : Transfer.Includes (both pq C F) (common C.bad F.bad) := by
  intro z k _ _ t _ no
  rw [both_excluded] at no
  exact no

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
