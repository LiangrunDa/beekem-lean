module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunOverflow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace RunMenu

open Levels.RunBook
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (B : Family.Policies.Rules m q) (sparse : ActiveSparse S) {p : PublicEvent m}

include pm pq room ok sparse

theorem flex_shift (T : FlexCase P bits m q)
    (sec : Checks S q (B.flex (Spot.always m q) pm pq S T))
    (eq : RealIff q (B.gap T.d (Family.Policies.Slice.clear T.d)) p) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T p z (clipped q z k)) := by
  refine close_trans (B.flex_gap pm pq room ok sparse T sec) ?_
  have near := eq.flex_active (hh := hh) pm pq room sparse T
  refine near.mono fun z k _ ↦ ?_
  simp only [magnitude,flexPair,add_sub_add_left_eq_sub,le_refl]

theorem raw_shift (A : RawCase P bits m q)
    (sec : Checks S q (B.raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root (Spot.always m q) pm pq S A))
    (eq : RealIff q (B.gap A.d (Family.Policies.Slice.clear A.d)) p) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A p z (clipped q z k)) := by
  refine close_trans (B.raw_gap pm pq room ok sparse A sec out) ?_
  have near := eq.raw_active (hh := hh) pm pq room sparse A
  refine near.mono fun z k _ ↦ ?_
  simp only [magnitude,rawPair,add_sub_add_left_eq_sub,le_refl]

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
