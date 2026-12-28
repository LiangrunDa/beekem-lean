module

public import Proofs.BeeKEM.PPT.Frontier.LearnStage

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {P : Suite} {m q h n : Nat}

theorem blank_valid (E : Evidence m q h) : E.Valid (blank m q) := by
  simp [Evidence.Valid,Evidence.Allows,blank]

theorem align (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (x : Draw P m q h)
    (u : ReadTree.Policy (Bits n)) (go : Select.Matches g e f)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) (v : Valid K x) :
    let y := Levels.adjust (blank m q) x
    let t := Screen.view (generate m q h hh K e) f k (A (Derived.tags y)) y u
    t.guess = true → (Levels.firstTree (blank m q) hh g fill k A pad x).eval u = t := by
  intro y t hit
  let D := generate m q h hh K e
  have eq : D.derivedView f (Levels.watched (blank m q) A) k y =
      Levels.firstTree (blank m q) hh g fill k A pad x :=
    Levels.firstTree_eq (blank m q) hh g fill k A pad go limit room v
  rw [← eq]
  exact Levels.watched_of_valid (M := blank m q) (x := y) (p := u)
    (hh := hh) (K := K) (e := e) (f := f) (k := k) limit room rfl hit (blank_valid _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
