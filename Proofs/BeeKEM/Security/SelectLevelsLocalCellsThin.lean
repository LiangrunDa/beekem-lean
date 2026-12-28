module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsMaximum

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q} {C : References m q} {G : Grouping m q}

theorem flex_regional_thin (ok : FlexRegional pm pq hh S) : FlexThin pm pq hh S := by
  intro d s a
  obtain ⟨C,G,all⟩ := ok d s
  obtain ⟨c,l,poly⟩ := C.poly.add G.poly
  have size (z : Nat) (hz : z ≥ l) : G.size z ≤ z^c :=
    (Nat.le_add_left _ _).trans (poly z hz)
  have width (z : Nat) (hz : z ≥ l) : C.width z ≤ z^c :=
    (Nat.le_add_right _ _).trans (poly z hz)
  obtain ⟨b,check⟩ := all (a+1+c+1)
  refine ⟨a+1+c+1+(b+2)*2+2,fun T eq only thin ↦ ?_⟩
  subst d
  have part := flex_trial_missed pm pq T size check thin
  obtain ⟨n,le⟩ := part
  have small : Precise s (a+1) (magnitude (flexEvent hh S T (missed T.d C))) := by
    refine ⟨n,fun z hz ↦ ?_⟩
    have eq := (FinalTests.missed_iff pm pq T.d C).flex_exact (hh := hh) (S := S) T (s.pos z) (s.cap z)
    simpa only [magnitude,eq] using le z hz
  have paid := LocalCells.drop (a := a+1) width thin (by omega)
    (flexScore hh S T) (flex_dominated hh S T)
  obtain ⟨j,bound⟩ := LocalCells.add paid small
  refine ⟨j,fun z hz ↦ ?_⟩
  rw [flex_fixed s hh S T only,magnitude,eligibleTest,
    (FinalTests.eligible_iff pm pq T.d).flex_exact T (s.pos z) (s.cap z)]
  exact bound z hz

theorem raw_regional_thin (ok : RawRegional pm pq hh S) : RawThin pm pq hh S := by
  intro d s a
  obtain ⟨C,G,all⟩ := ok d s
  obtain ⟨c,l,poly⟩ := C.poly.add G.poly
  have size (z : Nat) (hz : z ≥ l) : G.size z ≤ z^c :=
    (Nat.le_add_left _ _).trans (poly z hz)
  have width (z : Nat) (hz : z ≥ l) : C.width z ≤ z^c :=
    (Nat.le_add_right _ _).trans (poly z hz)
  obtain ⟨b,check⟩ := all (a+1+c+1)
  refine ⟨a+1+c+1+(b+2)*2+2,fun A eq only thin ↦ ?_⟩
  subst d
  have part := raw_trial_missed pm pq A size check thin
  obtain ⟨n,le⟩ := part
  have small : Precise s (a+1) (magnitude (rawEvent hh S A (missed A.d C))) := by
    refine ⟨n,fun z hz ↦ ?_⟩
    have eq := (FinalTests.missed_iff pm pq A.d C).raw_exact (hh := hh) (S := S) A (s.pos z) (s.cap z)
    simpa only [magnitude,eq] using le z hz
  have paid := LocalCells.drop (a := a+1) width thin (by omega)
    (rawScore hh S A) (raw_dominated hh S A)
  obtain ⟨j,bound⟩ := LocalCells.add paid small
  refine ⟨j,fun z hz ↦ ?_⟩
  rw [raw_fixed s hh S A only,magnitude,eligibleTest,
    (FinalTests.eligible_iff pm pq A.d).raw_exact A (s.pos z) (s.cap z)]
  exact bound z hz

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
