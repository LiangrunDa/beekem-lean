module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeNumeric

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

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type} [Fintype I]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

variable (pl : PolyBound L)
include pl

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

omit ok pr pl sec in
theorem flex_whole :
    FlexSecure hh S T ↔
      WindowSmall q (fun z k ↦ Many.Trees.Signed.flexScore hh S T z k (Game.Accept k true)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq : FlexSecure hh S T ↔ UniformSmall (flexKI S hh T) :=
    ⟨fun a ↦ a.1,flex_finish pm pq room ph small⟩
  rw [eq,Phase.Private.flex_eq,← window_iff]
  apply iff_of_eq
  apply congrArg UniformSmall
  funext z k
  unfold magnitude
  rw [Disclosure.flex_capped (q := q) hh S T z k,Many.flex_accept hh S T z (clipped q z k)]
  rfl

theorem flex_iff (ready : FlexFast T) (D : Plans m q L) :
    FlexSecure hh S T ↔ Check (flexRows hh S T) D :=
  (flex_whole pm pq room ph small).trans
    ((shift pl D (Choice.flex_uniform pm pq room ok pr sec ready)).trans
      (check_iff (flex_exact hh S T) (tickets_pos S m q h r) D))

theorem flex_best (ready : FlexFast T) (pos : ∀ z, 1 ≤ L z) :
    FlexSecure hh S T ↔
      ∃ D : Plans m q L, Optimal (Many.flexWeights hh S T) (Many.Trees.Signed.flexScore hh S T) D ∧
        Check (flexRows hh S T) D :=
  (flex_whole pm pq room ph small).trans
    (criterion (flex_exact hh S T) (tickets_pos S m q h r) pl pos
      (Choice.flex_uniform pm pq room ok pr sec ready))

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

omit ok pr pl sec out in
theorem raw_whole :
    RawSecure hh S A q ↔
      WindowSmall q (fun z k ↦ Many.Trees.Signed.rawScore hh S A q z k (Game.Accept k true)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq : RawSecure hh S A q ↔ UniformSmall (rawKI S hh A q) :=
    ⟨fun a ↦ a.1,raw_finish pm pq room ph small⟩
  rw [eq,Phase.Private.raw_eq,← window_iff]
  apply iff_of_eq
  apply congrArg UniformSmall
  funext z k
  unfold magnitude
  rw [Disclosure.raw_capped (q := q) hh S A z k,Many.raw_accept hh S A q z (clipped q z k)]
  rfl

theorem raw_iff (ready : RawFast q A) (D : Plans m q L) :
    RawSecure hh S A q ↔ Check (rawRows hh S A q) D :=
  (raw_whole pm pq room ph small).trans
    ((shift pl D (Choice.raw_uniform pm pq room ok pr sec out ready)).trans
      (check_iff (raw_exact hh S A q) (tickets_pos S m q h r) D))

theorem raw_best (ready : RawFast q A) (pos : ∀ z, 1 ≤ L z) :
    RawSecure hh S A q ↔
      ∃ D : Plans m q L, Optimal (Many.rawWeights hh S A q) (Many.Trees.Signed.rawScore hh S A q) D ∧
        Check (rawRows hh S A q) D :=
  (raw_whole pm pq room ph small).trans
    (criterion (raw_exact hh S A q) (tickets_pos S m q h r) pl pos
      (Choice.raw_uniform pm pq room ok pr sec out ready))

end

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
