module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

open Replay.Nearby (Near pending)
open Replay.Mixed (Seed)

namespace Expansion

variable {R : Nat → Nat} (C : Expansion m q R) (D : EditBudget q R)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexSeries (j : Nat → Nat) : Paper.Menu P :=
  flexNear D (C.selection j) (C.thresholds j) S T

noncomputable def rawSeries (j : Nat → Nat) : Paper.Menu P :=
  rawNear D (C.selection j) (C.thresholds j) S A

noncomputable def seriesRoot (j : Nat → Nat) :=
  nearRoot D (C.selection j) (C.thresholds j) S A

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S} {reveal : Bool} (pm : PolyBound m)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : Sparse S)
include pm room ok sparse

section

variable (secure : Paper.Menu.Core S q reveal (C.flexSeries D S T))
include secure

theorem flex_control (pl : PolyBound L) :
    TailClose.Control q (totalFlex hh S T.player)
      (fun n ↦ flexEvent hh S T (C.tail T.d n))
      (fun n ↦ flexEvent hh S T (C.layer T.d n)) (fun z ↦ L z+1) := by
  refine TailClose.control_of_selection pl (C.flex_step hh S T) ?_
  intro j _
  exact D.flex_near (C.selection j) (C.thresholds j) T pm D.mask.queries room sparse ok
    (Checks.of_core secure j)

theorem flex_variation (pl : PolyBound L) :
    UniformSmall (fun z k ↦ ∑ n ∈ Finset.range (L z+1),
      magnitude (flexEvent hh S T (C.layer T.d n)) z (clipped q z k)) :=
  (C.flex_control D T pm room ok sparse secure pl).variation

end

section

variable (secure : Paper.Menu.Core S q reveal (C.rawSeries D S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (C.seriesRoot D S A j))
include secure extra

theorem raw_control (pl : PolyBound L) :
    TailClose.Control q (totalRaw m q h hh S A.player)
      (fun n ↦ rawEvent hh S A (C.tail A.d n))
      (fun n ↦ rawEvent hh S A (C.layer A.d n)) (fun z ↦ L z+1) := by
  refine TailClose.control_of_selection pl (C.raw_step hh S A) ?_
  intro j _
  exact D.raw_near (C.selection j) (C.thresholds j) A pm D.mask.queries room sparse ok
    (Checks.of_core secure j) (extra j)

theorem raw_variation (pl : PolyBound L) :
    UniformSmall (fun z k ↦ ∑ n ∈ Finset.range (L z+1),
      magnitude (rawEvent hh S A (C.layer A.d n)) z (clipped q z k)) :=
  (C.raw_control D A pm room ok sparse secure extra pl).variation

end

end Expansion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
