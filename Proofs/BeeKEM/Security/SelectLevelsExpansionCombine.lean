module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionUnion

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

def distances (d : Target.Selectors m q) (s : Finset Nat) : PublicEvent m :=
  fun z k t ↦ ∃ a ∈ s, C.distance d a z k t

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

theorem flex_distances
    (secure : Paper.Menu.Core S q reveal ((C.radii R).flexSeries D S T)) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ s ⊆ Finset.range (R z+1),
      ENNReal.ofReal |flexEvent hh S T (C.distances T.d s) z k| ≤ ε z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨eps,small,le⟩ := C.flex_distance (hh := hh) D T pm room ok sparse secure
  refine ⟨eps,small,fun z k pos hi s sub ↦ ?_⟩
  have bound := le z k pos
  simp only [show clipped q z k = k from min_eq_left hi] at bound
  exact (Groups.combine_le (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    (fun a ↦ C.distance T.d a z k) (fun a b ↦ Replay.Nearby.distance_unique a b) sub).trans bound

theorem raw_distances
    (secure : Paper.Menu.Core S q reveal ((C.radii R).rawSeries D S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e ((C.radii R).seriesRoot D S A j)) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ s ⊆ Finset.range (R z+1),
      ENNReal.ofReal |rawEvent hh S A (C.distances A.d s) z k| ≤ ε z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨eps,small,le⟩ := C.raw_distance (hh := hh) D A pm room ok sparse secure extra
  refine ⟨eps,small,fun z k pos hi s sub ↦ ?_⟩
  have bound := le z k pos
  simp only [show clipped q z k = k from min_eq_left hi] at bound
  exact (Groups.combine_le (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (fun a ↦ C.distance A.d a z k) (fun a b ↦ Replay.Nearby.distance_unique a b) sub).trans bound

end References

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
