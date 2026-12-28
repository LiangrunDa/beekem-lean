module

public import Proofs.BeeKEM.Security.SelectLevelsRender
public import Proofs.BeeKEM.Security.SelectLevelsGateFlow
public import Proofs.BeeKEM.Security.SelectLevelsGateBoth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q)

def adjust (x : Draw P m q h) : Draw P m q h := recoinAll (fun _ ↦ M.mark) x

theorem adjust_preserving [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [MeasurableSingletonClass P.PK] (S : Sources P Unit) (h : Nat) :
    MeasurePreserving (adjust M) (draws S m q h) (draws S m q h) :=
  recoinAll_preserving S _

def monitor (tab : Table P m q h) (bk : Book P) (A : Player P n m) : Player P n m :=
  Gate.player (check M tab) (Screen.player (known bk) A)

theorem queries {A : Player P n m} (tab : Table P m q h) (bk : Book P)
    (limit : Game.QueryBound A (q+1)) :
    Game.QueryBound (monitor M tab bk A) (q+1) := Gate.queries_both _ _ limit

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def tree (tab : Table P m q h) (bk : Book P) (I : Public.Inputs (User m) P)
    (B : Player P n m) (a : Plain.Grid n q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let T := (expose fill bk (Plain.clip q h I)).tree (monitor M tab bk B) k
  T.fill (Plain.read hh pad a)

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  tree M hh fill k pad (table x) (book M.leaves x) (stage M hh fill x 0)
    (A (Derived.tags x)) (raw g x)

def Ready (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (B : Player P n m) (k : Nat) (x : Draw P m q h)
    (test : Transcript (User m) → Prop) : Prop :=
  let D := generate m q h hh K e
  ∀ y, test (Public.visible ((D.derived f).game.run B k (fun _ ↦ false) (x,y))) →
    Gate.Passed (check M (table x)) (D.derivedFinal f B k (fun _ ↦ false) (x,y)) ∧
    Screen.Listed (known (book M.leaves x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
      (D.adapt f k x (fun _ ↦ false) B))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
