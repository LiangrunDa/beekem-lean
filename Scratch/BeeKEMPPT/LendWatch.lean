module

public import Scratch.BeeKEMPPT.LendEnds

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

open scoped ENNReal

variable (F : Mask m q) (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Family P n m q) (pad : Bits n) (i : Wide.Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n}

def watch (x : Draw P m q h) : Player P n m :=
  Levels.watched M (A (funds F hh fill x)) x

theorem watched_first (limit : ∀ u tags, Game.QueryBound (A u tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (go : Select.Matches g e f) (v : Two.Consistent S K) (b : Bool) :
    let D := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real
      (Position.stage (D.derivedView f (watch F M hh fill A) k) (fun t ↦ test t = true)
        (FlexEnd.At.cut i b)) =
      prob F M test hh g fill k A pad i b S 0 := by
  intro D
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have keep : MeasurePreserving (Prod.map (Levels.adjust M) id) ν ν :=
    (Levels.adjust_preserving M S h).prod (MeasurePreserving.id _)
  rw [first, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae (Wide.valid S m q h v)).mono fun ω ok ↦ ?_
  have eq : D.derivedView f (watch F M hh fill A) k (Levels.adjust M ω.1) =
      firstTree F M hh g fill k A pad ω.1 :=
    Levels.firstTree_eq M hh g fill k (A (funds F hh fill ω.1)) pad go (limit _) room ok
  change (test ((D.derivedView f (watch F M hh fill A) k (Levels.adjust M ω.1)).eval _) = true) ↔ _
  rw [eq]
  rfl

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
