module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCodebookGate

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

namespace Codebook

variable (G : Codebook m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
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
variable (T : FlexCase P bits m q) (sec : Checks S q (G.exactFlex pm pq pl S T))
include sec

theorem flex_light : WindowSmall q (flexEvent hh S T (Slice.part T.d (G.light T.d L))) :=
  Slice.flex_part pm pq room ok sparse T (G.detect pm pq T.d) (G.covers_light pm pq pl T.d) sec

theorem flex_pair : Residual.Close (totalFlex hh S T.player)
    (fun z k ↦ flexPair hh S T
      (Slice.failed T.d (G.compatible T.d) (G.light T.d L)) z (clipped q z k)) :=
  Slice.flex_pair pm pq room ok sparse T (G.detect pm pq T.d) (G.covers_light pm pq pl T.d)
    (G.light_sub T.d) (G.compatible_sub T.d) sec

end

section
variable (A : RawCase P bits m q) (sec : Checks S q (G.exactRaw pm pq pl S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (G.exactRoot pm pq pl S A))
include sec out

theorem raw_light : WindowSmall q (rawEvent hh S A (Slice.part A.d (G.light A.d L))) :=
  Slice.raw_part pm pq room ok sparse A (G.detect pm pq A.d) (G.covers_light pm pq pl A.d) sec out

theorem raw_pair : Residual.Close (totalRaw m q h hh S A.player)
    (fun z k ↦ rawPair hh S A
      (Slice.failed A.d (G.compatible A.d) (G.light A.d L)) z (clipped q z k)) :=
  Slice.raw_pair pm pq room ok sparse A (G.detect pm pq A.d) (G.covers_light pm pq pl A.d)
    (G.light_sub A.d) (G.compatible_sub A.d) sec out

end

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
