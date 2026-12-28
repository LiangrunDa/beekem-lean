module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriceGate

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

open Varying (height poly_height)
open Registration

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)
include ok sparse room

section
variable (T : FlexCase P bits m q) (sec : Checks S q ((B.encode pm pq).exactFlex pm pq pl S T))
include sec

theorem flex_cheap : WindowSmall q (flexEvent hh S T (Slice.part T.d (B.affordable T.d L))) :=
  Slice.flex_part pm pq room ok sparse T (B.price_detect pm pq T.d)
    (B.price_cover pm pq pl T.d) sec

theorem flex_price_pair : Residual.Close (totalFlex hh S T.player)
    (fun z k ↦ flexPair hh S T (B.expensive T.d L) z (clipped q z k)) := by
  rw [← B.price_failed T.d]
  exact Slice.flex_pair pm pq room ok sparse T (B.price_detect pm pq T.d)
    (B.price_cover pm pq pl T.d) (B.price_sub T.d) (fun _ _ _ _ _ _ ↦ id) sec

end

section
variable (A : RawCase P bits m q) (sec : Checks S q ((B.encode pm pq).exactRaw pm pq pl S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e ((B.encode pm pq).exactRoot pm pq pl S A))
include sec out

theorem raw_cheap : WindowSmall q (rawEvent hh S A (Slice.part A.d (B.affordable A.d L))) :=
  Slice.raw_part pm pq room ok sparse A (B.price_detect pm pq A.d)
    (B.price_cover pm pq pl A.d) sec out

theorem raw_price_pair : Residual.Close (totalRaw m q h hh S A.player)
    (fun z k ↦ rawPair hh S A (B.expensive A.d L) z (clipped q z k)) := by
  rw [← B.price_failed A.d]
  exact Slice.raw_pair pm pq room ok sparse A (B.price_detect pm pq A.d)
    (B.price_cover pm pq pl A.d) (B.price_sub A.d) (fun _ _ _ _ _ _ ↦ id) sec out

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
