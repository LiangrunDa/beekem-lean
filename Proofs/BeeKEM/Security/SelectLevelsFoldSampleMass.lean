module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S) (B : Rules m q) (p : PublicEvent m)

include room sparse

section
variable (T : FlexCase P bits m q)

theorem flex_frequent_iff :
    (Study.flex S T).Frequent hh S B p L ↔
      ∃ D : Tables B L, SmallOn bits (flexMass hh S T
        (Slice.shortfall (D.rules T.d pm pq pl) T.d p)) := by
  rw [Study.frequent_iff _ _ _ _ _ pm pq pl]
  apply exists_congr
  intro D
  let E := Study.flex (h := h) S T
  exact ⟨fun yes ↦ (E.sub B p pm pq pl D).flex_on pm pq room sparse T yes,
    fun yes ↦ (E.rev B p pm pq pl D).flex_on pm pq room sparse T yes⟩

theorem flex_small (yes : (Study.flex S T).Frequent hh S B p L) :
    SmallOn bits (flexMass hh S T
      (Slice.shortfall ((Study.flex S T).rules B p pm pq pl hh S) T.d p)) := by
  let E := Study.flex (h := h) S T
  exact (E.sub B p pm pq pl (E.chosen hh S B p L)).flex_on pm pq room sparse T
    (E.small B p pm pq pl hh S yes)

end

section
variable (A : RawCase P bits m q)

theorem raw_frequent_iff :
    (Study.raw A).Frequent hh S B p L ↔
      ∃ D : Tables B L, SmallOn bits (rawMass hh S A
        (Slice.shortfall (D.rules A.d pm pq pl) A.d p)) := by
  rw [Study.frequent_iff _ _ _ _ _ pm pq pl]
  apply exists_congr
  intro D
  let E := Study.raw (h := h) A
  exact ⟨fun yes ↦ (E.sub B p pm pq pl D).raw_on pm pq room sparse A yes,
    fun yes ↦ (E.rev B p pm pq pl D).raw_on pm pq room sparse A yes⟩

theorem raw_small (yes : (Study.raw A).Frequent hh S B p L) :
    SmallOn bits (rawMass hh S A
      (Slice.shortfall ((Study.raw A).rules B p pm pq pl hh S) A.d p)) := by
  let E := Study.raw (h := h) A
  exact (E.sub B p pm pq pl (E.chosen hh S B p L)).raw_on pm pq room sparse A
    (E.small B p pm pq pl hh S yes)

end

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
