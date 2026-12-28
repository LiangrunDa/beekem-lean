module

public import Scratch.BeeKEMPPT.LendBalance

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

variable {L : Nat} (G : Listing m q L) (R : Fin L → Mask m q)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (A : Family P n m q)
    (i : Wide.Slot q) (fill : P.SK) (pad : Bits n)
    (enc : P.DK → Bits n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

noncomputable def axis :=
  ∑ l : Fin L, diff (axisRate (R l) fill hh K e f k A i S
    (retained (G.policy l) (G.test l) hh k i))

noncomputable def terms :=
  ∑ l : Fin (L * (h+1)), ∑ a : Fin (i.val+1), diff (fun b ↦
    let J := G.expand h
    let F := R (finProdFinEquiv.symm l : Fin L × Fin (h+1)).1
    dispatchGap F (J.policy l) (J.depth l) (J.test l) hh fill k pad i
      (Fin.castLE i.isLt a) b A enc S)

theorem axis_eq (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (ok : G.Positive)
    (sub : ∀ l y, Neighborhood.Sub ((G.policy l).mask y) (R l))
    (decode : Bits n → P.SK) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ u tags, Game.QueryBound (A u tags) (q+1)) :
    axis G R hh K e (Derived.transform enc decode) k A i fill S =
      terms G R hh k A i fill pad enc S := by
  unfold axis terms
  rw [← Equiv.sum_comp (finProdFinEquiv (m := L) (n := h+1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [axis_flex (R l) (G.policy l) (G.test l) hh K e k A i fill pad S v independent room
    (ok l) (sub l) enc decode parse uniformKey limit, Finset.sum_comm]
  simp only [Listing.expand, Equiv.symm_apply_apply]

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
