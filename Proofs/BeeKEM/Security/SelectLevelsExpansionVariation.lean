module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionRadii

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

namespace References

variable {R : Nat → Nat} (C : References m q) (D : EditBudget q R)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S} {reveal : Bool} (pm : PolyBound m)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : Sparse S)
include pm room ok sparse

theorem flex_distance
    (secure : Paper.Menu.Core S q reveal ((C.radii R).flexSeries D S T)) :
    UniformSmall (fun z k ↦ ∑ n ∈ Finset.range (R z+1),
      magnitude (flexEvent hh S T (C.distance T.d n)) z (clipped q z k)) := by
  have ok := (C.radii R).flex_variation D T pm room (hh := hh) ok sparse secure D.mask.radii
  refine ok.mono fun z k _ ↦ le_of_eq (Finset.sum_congr rfl ?_)
  intro n mem
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
  simp only [magnitude,flexEvent,C.radii_layer R T.d n z (clipped q z k) le]

theorem raw_distance
    (secure : Paper.Menu.Core S q reveal ((C.radii R).rawSeries D S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e ((C.radii R).seriesRoot D S A j)) :
    UniformSmall (fun z k ↦ ∑ n ∈ Finset.range (R z+1),
      magnitude (rawEvent hh S A (C.distance A.d n)) z (clipped q z k)) := by
  have ok := (C.radii R).raw_variation D A pm room (hh := hh) ok sparse secure extra D.mask.radii
  refine ok.mono fun z k _ ↦ le_of_eq (Finset.sum_congr rfl ?_)
  intro n mem
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
  simp only [magnitude,rawEvent,C.radii_layer R A.d n z (clipped q z k) le]

end References

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
