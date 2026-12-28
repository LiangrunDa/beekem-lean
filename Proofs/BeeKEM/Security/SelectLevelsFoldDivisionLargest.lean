module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivision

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

namespace Division

open Finset

variable (W : Division D) (d : Target.Selectors m q) (s : Schedule q)

theorem largest (F : Score m) (add : ∀ z k, Additive (F z k)) :
    ∃ j : Pinned.Choice W.groups, ∀ z,
      ENNReal.ofReal |F z (s.win z) (Game.Accept (s.win z) true)| ≤
      (W.groups.size z : ℝ≥0∞) *
        ENNReal.ofReal |F z (s.win z) (event (W.cell j d) z (s.win z))| := by
  let p := event (Spot.always m q)
  obtain ⟨j,top⟩ := Pinned.largest d W.groups p F s
  refine ⟨j,fun z ↦ ?_⟩
  let k := s.win z
  have eq : F z k (Game.Accept k true) = ∑ a, component d p W.groups F z k a := by
    have ev : Game.Accept k true = p z k := by
      funext t
      simp only [p,FinalTests.event,Spot.always,EndFilter.scored,and_true]
    rw [ev]
    simpa only [mem_univ,and_true,component] using
      (add z k).cells (p z k) (Spot.label d W.groups z k) univ
  rw [eq,cell,Pinned.event_cell]
  have bound := (abs_sum_le_sum_abs _ _).trans (top z)
  simpa only [component,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_identity (C : FlexCase P bits m q) (z k : Nat) :
    flexKI S hh C.player z k = ENNReal.ofReal |flexScore hh S C z k (Game.Accept k true)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,magnitude,totalFlex,one_tape]
  rfl

theorem raw_identity (C : RawCase P bits m q) (z k : Nat) :
    rawKI S hh C.player q z k = ENNReal.ofReal |rawScore hh S C z k (Game.Accept k true)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,magnitude,totalRaw,one_tape,Residual.rawTotal]
  unfold rawScore Replay.localGap Groups.originalRate Endpoint.actual
  rw [Data.original]
  rfl

end Division

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
