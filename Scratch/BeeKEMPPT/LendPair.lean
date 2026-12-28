module

public import Scratch.BeeKEMPPT.LendPairFirst
public import Scratch.BeeKEMPPT.LendFold

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Lend

open Neighborhood (Coord Sub value)
open Copies (Bank bank)

variable {P : Suite} {n m q h : Nat}

variable (F B : Mask m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Wide.Slot q) (b : Bool) (A : Family P n m q) (enc : P.DK → Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (g : MapKey P n)

variable {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem flex_terms (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (sub : Neighborhood.Sub B F) (limit : ∀ u z, Game.QueryBound (A u z) (q+1)) :
    (∑ c : Code B h, diff (fun b ↦ prob F c.profile (Fold.score test hh i c) hh (derived enc) fill k A pad i b S 0)) =
      ∑ a : Fin (i.val+1), ∑ d : Fin (h+1), diff (fun b ↦
        foldGap F B d.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  simp_rw [flex_pair F B test hh fill k pad i A enc S v independent _ uniformKey sub limit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diff,Finset.sum_sub_distrib,fold_sum_gap F B test hh fill k pad i _ _ A enc S independent]

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
