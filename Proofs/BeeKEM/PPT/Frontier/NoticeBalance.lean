module

public import Proofs.BeeKEM.PPT.Frontier.NoticeMass
public import Proofs.BeeKEM.PPT.Frontier.NoticeSplit
public import Proofs.BeeKEM.PPT.Frontier.NoticeCount

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Notice

open Phase.Private.Window
open Moving (size)

variable {P : Suite} {n m q h L : Nat} {I : Type}
    (f : (Wide.Slot q → P.PK) → I) (G : I → Listing m q L)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i : Wide.Slot q)
    (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem balance [DecidableEq I] [Fintype I] (K : Keys P) (e : P.SK ↪ Bits n)
    (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ d, (G d).Positive) (unique : ∀ d, (G d).Unique)
    (decode : Bits n → P.SK) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    diff (axis f hh k i A S G K e (Derived.transform enc decode)) =
      payout f G hh fill k pad i A enc S := by
  have split (x : Fin (L*(h+1))) (j : Wide.Slot q) (b : Bool) :
      value f G hh fill k pad i A enc S x j b =
        ∑ d, Adaptive.flexGap (((G d).expand h).policy x) (((G d).expand h).depth x)
          (((G d).expand h).test x) hh fill k pad i j b (restrict f d A) enc S :=
    gap_sum f _ (depth h x) _ hh fill k pad i j b A enc S independent (fun d ↦ pos d _)
  have steps (d : I) :=
    (G d).flex_axis hh k K e fill pad S v independent room (pos d) i (restrict f d A)
      enc decode parse uniformKey (restrict_bound f d limit)
  rw [diff,axis_sum _ _ _ _ _ _ _ _ _ _ pos unique,axis_sum _ _ _ _ _ _ _ _ _ _ pos unique,
    ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun d _ ↦ steps d)) ?_
  simp only [Adaptive.Jobs.flexSum,payout,diff,split,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
