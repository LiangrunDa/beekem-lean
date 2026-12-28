module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelGate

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

noncomputable def gain {n : Nat} (g : (Transcript (User n) → Prop) → ℝ)
    (k : Nat) (F : EndFilter.Test (User n)) :=
  ENNReal.ofReal |g (EndFilter.scored F k)|

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {F : Spot.Test m q} (pr : PolyBound r)

theorem flex_gain (T : Tagged P bits m q σ r) (F : Spot.Test m q) (s : Schedule q) (z : Nat) :
    gain (Many.Trees.Signed.flexScore hh S T z (s.win z)) (s.win z) (F.run z (s.win z)) =
      flexKI S hh (FinalTests.tagged F s.win T) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  unfold magnitude gain Many.Trees.Signed.flexScore totalFlex Phase.Randomize.avg
  simp only [Residual.flexTotal,FinalTests.flex_player,EndFilter.flex_rate]
  rfl

include pr pq in
theorem flex_schedule (ready : FlexFast T) (all : FlexAlong hh S (paid m q L))
    (good : Sound q s L F) :
    Negligible fun z ↦ gain (Many.Trees.Signed.flexScore hh S T z (s.win z)) (s.win z) (F.run z (s.win z)) := by
  simp only [flex_gain]
  exact all pr _ (FinalTests.flex_fast pq ready F s.pos) s (good.flex T).late

theorem raw_gain (A : Phase.Private.Original P bits m σ r) (F : Spot.Test m q) (s : Schedule q) (z : Nat) :
    gain (Many.Trees.Signed.rawScore hh S A q z (s.win z)) (s.win z) (F.run z (s.win z)) =
      rawKI S hh (FinalTests.original F s.win A) q z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  unfold magnitude gain Many.Trees.Signed.rawScore totalRaw Phase.Randomize.avg
  simp only [Residual.rawTotal,FinalTests.raw_player,EndFilter.raw_rate]
  rfl

include pr pq in
theorem raw_schedule (ready : RawFast q A) (all : RawAlong hh S (paid m q L))
    (good : Sound q s L F) :
    Negligible fun z ↦ gain (Many.Trees.Signed.rawScore hh S A q z (s.win z)) (s.win z) (F.run z (s.win z)) := by
  simp only [raw_gain]
  exact all pr _ (FinalTests.raw_fast pq ready F s.pos) s (good.raw A).late

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
