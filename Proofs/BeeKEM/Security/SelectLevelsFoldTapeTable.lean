module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeRate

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

structure Exact (n : Nat) (Y : I → Pair M)
    (W : Concentration.Weights (Transcript (User M)))
    (g : (Transcript (User M) → Prop) → ℝ) : Prop where
  signed : ∀ E, g E = margin (mark Y E)
  mass : ∀ E, W.value E = active n (ENNReal.ofReal (portion (mark Y E true)) +
    ENNReal.ofReal (portion (mark Y E false)))
  covered : ∀ i b, ∃ j, Y j false = Y i b

variable {P₀ : Suite} {w h₀ : Nat}
    (hi : 0 < h₀) (K : Keys P₀) (e : P₀.SK ↪ Bits n)
    (f : Transform (Draw P₀ M Q h₀) n) (k : Nat)
    (A₀ : Derived.Tagged P₀ n M Q) (X : Fin w → Draw P₀ M Q h₀)

local notation "G" => generate M Q h₀ hi K e
local notation "R" => fun i : Phase.Seed n w (Q+1) ↦ Joint.run k G f A₀ (sample X i)

variable [MeasurableSpace P₀.PK] [MeasurableSpace P₀.SK]
    [MeasurableSpace P₀.DK] [MeasurableSpace P₀.Coins]
    [Countable P₀.PK] [Countable P₀.SK] [Countable P₀.DK] [Countable P₀.Coins]
    [MeasurableSingletonClass P₀.PK] [MeasurableSingletonClass P₀.SK]
    [MeasurableSingletonClass P₀.DK] [MeasurableSingletonClass P₀.Coins]

variable {S₀ : Sources P₀ Unit}
    (source : MeasurePreserving X (Lottery.AddressSampler.finite (Fin w)) (draws S₀ M Q h₀))
    (lim : ∀ a, Game.QueryBound (A₀ a) (Q+1))

include source lim

theorem table :
    Exact n (R) (Replay.jointWeight hi K e f k A₀ S₀) (Replay.localGap hi K e f k A₀ S₀) := by
  constructor
  · intro E
    exact congrArg diff (funext (rate hi K e f k A₀ X source lim E))
  · intro E
    rw [← rate hi K e f k A₀ X source lim E true,
        ← rate hi K e f k A₀ X source lim E false]
    simp only [Groups.originalRate,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  · intro i b
    obtain ⟨j,_,eq⟩ := Filtered.VCD.Input.Ordinary.realized k G f A₀ lim X i b
    exact ⟨j,eq⟩

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
