module

public import Scratch.BeeKEMPPT.LendPair
public import Scratch.BeeKEMPPT.LendAxis
public import Scratch.BeeKEMPPT.LendDispatchGap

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

open Adaptive

variable (F : Mask m q) (C : Policy m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (k : Nat) (A : Family P n m q)
    (i : Wide.Slot q) (fill : P.SK) (pad : Bits n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)

include v independent room pos

theorem axis_flex (sub : ∀ y, Neighborhood.Sub (C.mask y) F)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ u tags, Game.QueryBound (A u tags) (q+1)) :
    diff (axisRate F fill hh K e (Derived.transform enc decode) k A i S (retained C test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        dispatchGap F C l.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  rw [diff, axis_split, axis_split, ← Finset.sum_sub_distrib]
  simp only [dispatch_gap _ _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ ↦ ?_)) (transpose
    (fun y (a : Fin (i.val+1)) (l : Fin (h+1)) b ↦
      foldGap F (C.mask y) l.val (ballot C test k y) hh fill k pad i
        (Fin.castLE i.isLt a) b A enc S))
  exact (axis_origin F _ _ hh K e _ k A i fill pad S v room (positive C test k pos y)
    limit (derived enc) (derived_matches enc parse)).trans
      (flex_terms F _ _ hh fill k pad i A enc S v independent uniformKey (sub y) limit)

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
