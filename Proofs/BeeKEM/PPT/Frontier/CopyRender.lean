module

public import Proofs.BeeKEM.PPT.Frontier.CopyFrames
public import Proofs.BeeKEM.PPT.Frontier.CopyDepth

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

variable (diff : Apart hh c x y)

include diff

theorem Apart.rendered (valid : Wide.Valid K x) (fill : P.SK) :
    Levels.render (pick c) hh fill (index c) (Training.pool y) y (frames y (index c)) =
      Levels.stage (pick c) hh fill x 0 := by
  simp only [Levels.render,rebuilt,diff.table,Levels.stage,Levels.machine]
  congr 1
  funext u op t
  let j := Repeated.slot Q op
  simp only [Levels.packet]
  congr 3
  funext l
  by_cases lt : l.val < (pick c).keep j
  · have hit : j = index c := by rw [(active lt).1,index]
    simp only [show Repeated.slot Q op = index c from hit,
      show l.val < (pick c).keep (index c) from hit ▸ lt]
    exact diff.front valid fill _ _ _
      (show l.val < (pick c).keep (index c) from hit ▸ lt)
  have miss : ¬ (j = index c ∧ l.val < (pick c).keep (index c)) :=
    fun h ↦ lt (h.1.symm ▸ h.2)
  rw [ite_eq_right miss]
  exact diff.rest_eq fill j l _ lt

theorem Apart.blend (e : P.SK ↪ Bits N) (a : Plain.Grid N Q H)
    (aux : P.PK) (d : Fin H → Bits N) (i : Wide.Slot Q) (l : Fin H) (pos : 0 < l.val) :
    Levels.blend (Select.plain e) (pick c) y a (index c) aux d i l =
      Select.raw (Select.plain e) x i l := by
  have off : ¬ l.val < (pick c).keep i := fun lt ↦ pos.ne' (active lt).2
  by_cases eq : i = index c
  · subst i
    simp only [Levels.blend,Function.update_self,off,ite_false,Select.raw,Select.plain,
      diff.off _ _ off]
  simp only [Levels.blend,Function.update_of_ne eq,Levels.matrix,off,and_false,ite_false,
    Select.raw,Select.plain,diff.off _ _ off]

def view (hh : 0 < H) (c : Coord M Q) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (i : Wide.Slot Q) (bit : Bool) (A : Player P N M)
    (s : Plain.Reserve P N M Q H) :=
  let j := index c
  let y := s.1.1.1
  Online.record hh (Select.plain e) fill k pad i j bit (Training.pool y) s (Derived.tags y j)
    A (frames y j) (s.2 j) (pick c)

omit diff in
theorem recorded (s : Plain.Reserve P N M Q H) (valid : Wide.Valid K x)
    (agree : Apart hh c x s.1.1.1) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (i : Wide.Slot Q) (bit : Bool) (A : Player P N M)
    (lim : Game.QueryBound A (Q+1)) (room : Nat.clog 2 (Q+2) < H) :
    view hh c e fill k pad i bit A s =
      (Levels.firstTree (pick c) hh (Select.plain e) fill k (fun _ ↦ A) pad x).eval
        (ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend s.1.1.2 pad)) := by
  simp only [view,Online.record,rebuilt,agree.table,agree.book_eq,agree.rendered valid]
  rw [grid_eq (pick c) hh e fill k A pad lim room valid _ (agree.blend _ _ _ _)]

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
