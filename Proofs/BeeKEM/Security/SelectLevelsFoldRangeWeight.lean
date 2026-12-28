module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeMean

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) {e u : PublicEvent m}

section
variable (T : Tagged P bits m q σ r)

noncomputable def flexWeights : Attention.Law m := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact blend (Phase.Private.positive r z) fun j ↦
    Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)

theorem flex_le (p : PublicEvent m) (z k : Nat) :
    magnitude (flexGap hh S T p) z k ≤ (flexWeights hh S T z k).value (p z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply mean_le (Phase.Private.positive r z)
  intro j
  exact (Replay.dominated_gap (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)).2 (p z k)

theorem flex_mono (sub : RealSub q e u) (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (flexWeights hh S T z k).value (e z k) ≤ (flexWeights hh S T z k).value (u z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact Replay.Script.weight (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T j.val z) (S.S z) (Actor.tagged_limit (fix T j.val) z)
    (space q z) (hh z) (sub z k pos cap)

theorem flex_weight (sub : RealSub q e u) (pos : 1 ≤ k) :
    magnitude (flexGap hh S T e) z (clipped q z k) ≤
      Attention.mass q (flexWeights hh S T) u z k :=
  (flex_le hh S T e z _).trans
    (flex_mono hh S T sub (clipped_pos q z pos) (clipped_le q z k))

end

section
variable (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat)

noncomputable def rawWeights : Attention.Law m := by
  intro z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact blend (Phase.Private.positive r z) fun j ↦
    Replay.jointWeight (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)

theorem raw_le (p : PublicEvent m) (z k : Nat) :
    magnitude (rawGap hh S A q p) z k ≤ (rawWeights hh S A q z k).value (p z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply mean_le (Phase.Private.positive r z)
  intro j
  exact (Replay.dominated_gap (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)).2 (p z k)

theorem raw_mono (sub : RealSub q e u) (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (rawWeights hh S A q z k).value (e z k) ≤ (rawWeights hh S A q z k).value (u z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact Replay.Script.weight (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A j.val) z)
    (space q z) (hh z) (sub z k pos cap)

theorem raw_weight (sub : RealSub q e u) (pos : 1 ≤ k) :
    magnitude (rawGap hh S A q e) z (clipped q z k) ≤
      Attention.mass q (rawWeights hh S A q) u z k :=
  (raw_le hh S A q e z _).trans
    (raw_mono hh S A q sub (clipped_pos q z pos) (clipped_le q z k))

end

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
