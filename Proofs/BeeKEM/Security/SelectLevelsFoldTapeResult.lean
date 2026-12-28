module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapePlayers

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

variable (ph : PolyBound h) (small : Negligible S.honestError)
    (pl : PolyBound L) (pos : ∀ z, 1 ≤ L z)
    {B₀ : Paper.Wire S} (cheap : B₀.Fast)

def FlexCounts (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q L : Nat → Nat) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → ∃ D : Plans m q L,
      Optimal (Many.flexWeights hh S T) (Many.Trees.Signed.flexScore hh S T) D ∧
      Check (flexRows hh S T) D

def RawCounts (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q L : Nat → Nat) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r),
    RawFast q A → ∃ D : Plans m q L,
      Optimal (Many.rawWeights hh S A q) (Many.Trees.Signed.rawScore hh S A q) D ∧
      Check (rawRows hh S A q) D

include pm pq room ok ph small pl pos

theorem flex_all (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S)) :
    FlexAll hh S m q ↔ FlexCounts hh S m q L := by
  constructor
  · intro all r pr σ T ready
    exact (flex_best pm pq room ok pr ph small pl sec ready pos).mp (all pr T ready)
  intro all r pr σ T ready
  exact (flex_best pm pq room ok pr ph small pl sec ready pos).mpr (all pr T ready)

include cheap in
theorem flex_wire (sec : WireRegistration B₀ q reveal (ByRequest.FixedPolicy.flex pm pq S)) :
    FlexAll hh S m q ↔ FlexCounts hh S m q L :=
  flex_all pm pq room ok ph small pl pos ((wire_iff_registered ok pq cheap).mp sec)

theorem raw_all (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J)) :
    RawAll hh S m q ↔ RawCounts hh S m q L := by
  constructor
  · intro all r pr σ A ready
    exact (raw_best pm pq room ok pr ph small pl sec out ready pos).mp (all pr A ready)
  intro all r pr σ A ready
  exact (raw_best pm pq room ok pr ph small pl sec out ready pos).mpr (all pr A ready)

include cheap in
theorem raw_wire (sec : WireRegistration B₀ q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J)) :
    RawAll hh S m q ↔ RawCounts hh S m q L :=
  raw_all pm pq room ok ph small pl pos ((wire_iff_registered ok pq cheap).mp sec) out

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
