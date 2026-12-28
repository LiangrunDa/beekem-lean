module

public import Scratch.BeeKEMPPT.LendEnds
public import Scratch.BeeKEMPPT.LendRate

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

omit [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins] in
theorem zero (c : Code B h) (low : c.profile.keep i ≠ h) (s : Nat) :
    prob F c.profile (Fold.score test hh i c) hh g fill k A pad i b S s = 0 := by
  simp [prob, full, Levels.full, Levels.execute, Fold.score, low]

theorem equal_last (c : Code B h) (limit : ∀ u z, Game.QueryBound (A u z) (q+1)) :
    prob F c.profile (Fold.score test hh i c) hh g fill k A pad i true S (i.val+1) =
      prob F c.profile (Fold.score test hh i c) hh g fill k A pad i false S (i.val+1) := by
  by_cases high : c.profile.keep i = h
  · exact last _ _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) high.ge limit
  exact (zero F B test hh fill k pad i true A S g c high _).trans
    (zero F B test hh fill k pad i false A S g c high _).symm

variable {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem flex_pair (c : Code B h) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (sub : Neighborhood.Sub B F) (limit : ∀ u z, Game.QueryBound (A u z) (q+1)) :
    diff (fun b ↦ prob F c.profile (Fold.score test hh i c) hh (derived enc) fill k A pad i b S 0) =
      ∑ a : Fin (i.val+1), diff (fun b ↦
        flexDelta F c.profile (Fold.score test hh i c) hh fill k A pad i (Fin.castLE i.isLt a) b enc S) := by
  have tel := fun b ↦ flex_telescope F c.profile (Fold.score test hh i c) hh fill k A pad i b enc
    v independent uniformKey (by rw [c.leaves]; exact sub) (i.val+1) i.isLt
  simp only [diff,Finset.sum_sub_distrib,← tel]
  rw [equal_last F B test hh fill k pad i A S (derived enc) c limit]
  ring

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
