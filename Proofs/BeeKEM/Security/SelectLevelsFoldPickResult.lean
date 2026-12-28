module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickPlayers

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexChoice (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat)
    (D : Rule m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → One (Many.Trees.Signed.flexScore hh S T) q D

def RawChoice (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat)
    (D : Rule m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r),
    RawFast q A → One (Many.Trees.Signed.rawScore hh S A q) q D

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

theorem flex_rule (D : Rule m q) : FlexAll hh S m q ↔ FlexChoice hh S m q D := by
  constructor
  · intro all r pr σ T ready
    exact (flex_small pm pq room ok pr sec all ready).rule D
  intro use r pr σ T ready
  exact flex_sufficient pm pq room ok pr ph small sec ready (use pr T ready)

theorem flex_all : FlexAll hh S m q ↔ Groups.FlexChecks hh S m q Small := by
  constructor
  · intro all r pr σ T ready
    exact flex_small pm pq room ok pr sec all ready
  intro every r pr σ T ready
  let D : Rule m q := fun z _ _ pos ↦
    ⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,fun _ ↦ Menu.empty ..,
      pos,fun _ _ _ _ ↦ pos⟩
  exact flex_sufficient pm pq room ok pr ph small sec ready ((every pr T ready).rule D)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_rule (D : Rule m q) : RawAll hh S m q ↔ RawChoice hh S m q D := by
  constructor
  · intro all r pr σ A ready
    exact (raw_small pm pq room ok pr sec out all ready).rule D
  intro use r pr σ A ready
  exact raw_sufficient pm pq room ok pr ph small sec out ready (use pr A ready)

theorem raw_all : RawAll hh S m q ↔ Groups.RawChecks hh S m q Small := by
  constructor
  · intro all r pr σ A ready
    exact raw_small pm pq room ok pr sec out all ready
  intro every r pr σ A ready
  let D : Rule m q := fun z _ _ pos ↦
    ⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,fun _ ↦ Menu.empty ..,
      pos,fun _ _ _ _ ↦ pos⟩
  exact raw_sufficient pm pq room ok pr ph small sec out ready ((every pr A ready).rule D)

end

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
