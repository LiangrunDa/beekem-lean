module

public import Proofs.BeeKEM.Security.WideRates
public import Proofs.BeeKEM.Security.WideCorrectPeers
public import Proofs.BeeKEM.Security.LiveWave

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {K : Keys P} {e : P.SK ↪ Bits n} {A : Player P n m} {k : Nat}
    {hh : 0 < h} {x : Draw P m q h}

def Height (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (A : Player P n m)
    (k : Nat) (x : Draw P m q h) : Prop :=
  ((generate m q h hh K e).publicInputs x).Multi k A (fun p ↦ p.tree.depth = h)

theorem supported (height : Height hh K e A k x) (queries : Game.QueryBound A (q+1)) :
    ((generate m q h hh K e).publicInputs x).Multi k A (Supported hh x) := by
  apply ((generate m q h hh K e).wave_bounded x height queries).mono
  rintro p ⟨⟨perfect, size, src⟩, _, bound⟩
  exact ⟨perfect, size, bound, fun _ lt _ mem ↦
    Correct.peer_mem hh src size.le bound (lt.trans_eq size.symm) mem⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {S : Sources P Unit}

theorem first (v : Two.Consistent S K) (fill : P.SK)
    (queries : Game.QueryBound A (q+1))
    (height : ∀ᵐ x ∂draws S m q h, Height hh K e A k x)
    (i : Slot q) (b : Bool) :
    (law (draws S m q h) (uniform n)).real
      (Position.event ((generate m q h hh K e).controller.tree A k) (Game.Accept k true) i.val b) =
      rates hh e fill k A S q i 0 b := by
  rw [Position.single_eq _ _ _ _ (le_of_lt i.isLt) b, rates]
  let t := Position.block (uniform n) (q+1)
  have l : MeasurePreserving Prod.fst (sideLaw S n m q h) ((draws S m q h).prod t) :=
    measurePreserving_fst
  have a : MeasurePreserving Prod.fst ((draws S m q h).prod t) (draws S m q h) :=
    measurePreserving_fst
  have ae := (a.comp l).quasiMeasurePreserving.ae ((valid S m q h v).and height)
  apply measureReal_congr
  exact ae.mono fun w ok ↦ (accept_iff hh e fill k A i w.1.2 ok.1 (supported ok.2 queries)
    w.2 b).symm

theorem start (v : Two.Consistent S K) (fill : P.SK) (queries : Game.QueryBound A (q+1))
    (height : ∀ᵐ x ∂draws S m q h, Height hh K e A k x) :
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k =
      |∑ i : Slot q, diff (rates hh e fill k A S q i 0)| := by
  rw [(generate m q h hh K e).numbered.ki_sum k (draws S m q h) queries,
    ← Fin.sum_univ_eq_sum_range]
  exact congrArg abs (Finset.sum_congr rfl fun i _ ↦
    congrArg₂ (· - ·) (first v fill queries height i true) (first v fill queries height i false))

end Proofs.BeeKEM.Security.Live.Wide
