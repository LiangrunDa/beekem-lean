module

public import Proofs.BeeKEM.Security.SelectLevelsFoldUsualMass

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

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

theorem unpaid (m q L : Nat → Nat) :
    RealSub q (Many.someSlot (CountTests.residual m q L)) (Many.someSlot (notAt (paid m q L))) := by
  rintro z k _ _ t _ ⟨i,hit,has⟩
  refine ⟨i,hit,?_⟩
  intro yes
  rcases has with conflict|high
  · exact conflict.2 yes.1
  exact high.2.2.2.not_ge yes.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))

theorem flex_actual (T : Tagged P bits m q σ r) :
    Actual (Many.flexWeights hh S T) q :=
  fun _ _ sub _ _ pos cap ↦ Many.flex_mono hh S T sub pos cap

include pm pq room ok pr sec

theorem flex_loss (pL : PolyBound L) (ready : FlexFast T) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      flexKI S hh T z k ≤ ε z + error (Many.flexWeights hh S T) (paid m q L) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := ByRequest.Static.flex_difference (hh := hh) pm pq room ok pL sec pr ready
  refine ⟨ε,small,fun z k pos ↦ ?_⟩
  rw [Phase.Private.flex_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  exact Many.flex_weight hh S T (unpaid m q L) pos

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))

theorem raw_actual (A : Phase.Private.Original P bits m σ r) :
    Actual (Many.rawWeights hh S A q) q :=
  fun _ _ sub _ _ pos cap ↦ Many.raw_mono hh S A q sub pos cap

include pm pq room ok pr sec out

theorem raw_loss (pL : PolyBound L) (ready : RawFast q A) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      rawKI S hh A q z k ≤ ε z + error (Many.rawWeights hh S A q) (paid m q L) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,small,le⟩ := ByRequest.Static.raw_difference (hh := hh) pm pq room ok pL sec out pr ready
  refine ⟨ε,small,fun z k pos ↦ ?_⟩
  rw [Phase.Private.raw_eq]
  refine (Cutoff.plus (le z k pos)).trans (add_le_add le_rfl ?_)
  exact Many.raw_weight hh S A q (unpaid m q L) pos

end

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
