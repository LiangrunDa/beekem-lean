module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSamplePartial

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

namespace Study

variable (E : Study P bits m q h) (B : Rules m q) (p : PublicEvent m)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

theorem same (D : Tables B L) :
    RealIff q (Slice.shortfall (D.rules E.d pm pq pl) E.d p) (E.failure B p D) := by
  intro z k pos le t run
  constructor
  · rintro ⟨⟨hit,yes⟩,no⟩
    exact ⟨⟨pos,le,run,yes,hit⟩,no⟩
  rintro ⟨⟨_,_,_,yes,hit⟩,no⟩
  exact ⟨⟨hit,yes⟩,no⟩

theorem sub (D : Tables B L) :
    RealSub q (Slice.shortfall (D.rules E.d pm pq pl) E.d p) (E.failure B p D) :=
  fun z k pos le t run ↦ (E.same B p pm pq pl D z k pos le t run).mp

theorem rev (D : Tables B L) :
    RealSub q (E.failure B p D) (Slice.shortfall (D.rules E.d pm pq pl) E.d p) :=
  fun z k pos le t run ↦ (E.same B p pm pq pl D z k pos le t run).mpr

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def rules : Rules m q := (E.chosen hh S B p L).rules E.d pm pq pl

include pm pq pl in
theorem small (yes : E.Frequent hh S B p L) :
    SmallOn bits (E.weight hh S (E.failure B p (E.chosen hh S B p L))) :=
  E.chosen_small hh S B p (E.often_of hh S B p pm pq pl yes)

end Study

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
