module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixedPolicy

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

namespace FixedPolicy

open Reach (Solo Entry Pool budget budget_poly)
open Attention (Law)
open Folded

section
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (pq : PolyBound q)

theorem flex_static (sec : WithRegistration S q reveal (flex pm pq S)) :
    WithRegistration S q reveal (Static.flex pm pq S) := by
  refine ⟨fun n r v used ↦ sec.1 n r v ?_,fun n r v used ↦ sec.2 n r v ?_⟩
  · rcases used with ⟨J,yes⟩|extra
    · exact .inl ⟨fromFlex pm pq J,yes⟩
    exact .inr extra
  obtain ⟨J,yes⟩ := used
  exact ⟨fromFlex pm pq J,yes⟩

theorem raw_static (sec : WithRegistration S q reveal (raw pm pq S)) :
    WithRegistration S q reveal (Static.raw pm pq S) := by
  refine ⟨fun n r v used ↦ sec.1 n r v ?_,fun n r v used ↦ sec.2 n r v ?_⟩
  · rcases used with ⟨J,yes⟩|extra
    · exact .inl ⟨fromRaw pm pq J,yes⟩
    exact .inr extra
  obtain ⟨J,yes⟩ := used
  exact ⟨fromRaw pm pq J,yes⟩

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_pass (sec : WithRegistration S q reveal (flex pm pq S))
    (B : Policies.Rules m q) : Transfer.FlexPass hh S (condition pq (rules pm pq B)) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  apply (OnePolicy.division pm pq B).flex_pass pq
  intro a X w hit
  let Y := atSchedule (OnePolicy.pick B pq a) w
  have keep : Transfer.FlexFixed (condition pq (rules pm pq Y.menu)) w X.player := hit
  let J : FlexRun P bits pm pq := ⟨⟨Y,X,w,keep⟩,fun _ _ ↦ rfl⟩
  exact OnePolicy.flex_local pm pq room ok sparse Y X w keep (checked J)

theorem raw_pass (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (B : Policies.Rules m q) : Transfer.RawPass hh S (condition pq (rules pm pq B)) := by
  obtain ⟨sparse,checked⟩ := Folded.Threshold.checked ok.bits sec
  apply (OnePolicy.division pm pq B).raw_pass pq
  intro a X w hit
  let Y := atSchedule (OnePolicy.pick B pq a) w
  have keep : Transfer.RawFixed (condition pq (rules pm pq Y.menu)) w X.player := hit
  let J : RawRun P bits pm pq := ⟨⟨Y,X,w,keep⟩,fun _ _ ↦ rfl⟩
  exact OnePolicy.raw_local pm pq room ok sparse Y X w keep (checked J) (out J)

end FixedPolicy

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
