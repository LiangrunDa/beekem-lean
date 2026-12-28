module

public import Proofs.BeeKEM.Security.LaterRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n) (i : Slot q)

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let bk := book hh i x
  let I := expose fill bk (clip (stage hh fill x 0))
  (I.tree (monitor A i bk (Derived.tags x)) k).fill (FlexEnd.value hh enc (raw x))

variable {K : Keys P} {e : P.SK ↪ Bits n} {x : Draw P m q h} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include queries room in
theorem tree_eq (e : P.SK ↪ Bits n) (v : Valid K x) :
    let B := monitor A i (book hh i x) (Derived.tags x)
    let I := (generate m q h hh K e).publicInputs x
    let J := expose fill (book hh i x) (clip (stage hh fill x 0))
    I.tree B k = J.tree B k := by
  intro B I J
  have many := open_range hh K e x k (queries (Derived.tags x)) room
  let t := known (book hh i x)
  have ls : Screen.Lists I := by
    intro u ps
    simp [I, Data.publicInputs, Function.comp_def]
  exact Screen.guard_script t many (J := J) rfl
    (fun p ok ↦ (patch_eq hh fill p.author p.op p.tree v ok.1 ok.2.1.le ok.2.2.2).symm)
    ls (lists _ _ _) (agrees hh fill i v e _)
    0 id

include parse queries room in
theorem firstTree_eq (v : Valid K x) :
    let B := monitor A i (book hh i x) (Derived.tags x)
    (generate m q h hh K e).derivedView (Derived.transform enc decode) (fun _ ↦ B) k x =
      firstTree hh fill k A enc i x := by
  intro B
  have bound : Game.QueryBound B (q+1) := Screen.queries _ (queries (Derived.tags x))
  have many := open_range hh K e x k bound room
  have eq := tree_eq hh fill k A i queries room e v
  dsimp only at eq
  unfold Data.derivedView firstTree
  dsimp only
  rw [← eq]
  exact many.tree_roots.fill_eq fun p ok ↦ Varying.root_eq parse hh enc v p ok.2.1

end Proofs.BeeKEM.Security.Live.Wide.Later
