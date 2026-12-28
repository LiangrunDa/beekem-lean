module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapePrivate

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

abbrev Tickets (S : Setup P bits) (m q h r : Nat → Nat) (z : Nat) :=
  Fin (Phase.Private.count r z) × Phase.Seed (bits z) (S.T.width m q h z) (q z+1)

theorem tickets_pos (S : Setup P bits) (m q h r : Nat → Nat) (z : Nat) :
    0 < Fintype.card (Tickets S m q h r z) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_pos (Phase.Private.positive r z)
    (Nat.mul_pos (S.T.positive m q h z) (Nat.two_pow_pos _))

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

def flexRows (T : Tagged P bits m q σ r) (z k : Nat) :
    Tickets S m q h r z → Pair (m z) := fun i ↦
  let j := i.1
  Joint.run k (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j.val z) (sample (S.T.draws m q h z) i.2)

def rawRows (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    Tickets S m q h r z → Pair (m z) := fun i ↦
  let j := i.1
  Joint.run k (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (sample (S.T.draws m q h z) i.2)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_exact (T : Tagged P bits m q σ r) (z k : Nat) :
    Exact (bits z) (flexRows hh S T z k)
      (Many.flexWeights hh S T z k) (Many.Trees.Signed.flexScore hh S T z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Exact.join (Phase.Private.positive r z) fun j : Fin (Phase.Private.count r z) ↦
    table (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z)) k
      (flexPlayer T j.val z) (S.T.draws m q h z) (S.law.exact m q h S.independent z)
      (Actor.tagged_limit (fix T j.val) z)

theorem raw_exact (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    Exact (bits z) (rawRows hh S A q z k)
      (Many.rawWeights hh S A q z k) (Many.Trees.Signed.rawScore hh S A q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Exact.join (Phase.Private.positive r z) fun j : Fin (Phase.Private.count r z) ↦
    table (hh z) (S.K z) (S.e z) Data.unchanged k
      (fun _ ↦ rawPlayer q A j.val z) (S.T.draws m q h z) (S.law.exact m q h S.independent z)
      (fun _ ↦ Actor.originals_limit q (fix A j.val) z)

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
