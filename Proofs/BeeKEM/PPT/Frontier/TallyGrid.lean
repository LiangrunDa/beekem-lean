module

public import Proofs.BeeKEM.PPT.Frontier.TallyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret SingleChallenge
open Neighborhood (Coord)
open Copies
variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

theorem blend_eq (agree : Apart hh c x y) (g : Select.MapKey P N) (a : Plain.Grid N Q H)
    (d : Fin H → Bits N) (i : Wide.Slot Q) (l : Fin H) (pos : 0 < l.val) :
    Levels.blend g (Copies.pick c) y a (index c) (Derived.tags y (index c)) d i l =
      Select.raw g x i l := by
  have off : ¬ l.val < (Copies.pick c).keep i := fun lt ↦ pos.ne' (active lt).2
  by_cases eq : i = index c
  · subst i
    simp only [Levels.blend, Function.update_self, off, ite_false, Select.raw, Derived.tags,
      agree.rows, agree.off _ _ off]
  simp only [Levels.blend, Function.update_of_ne eq, Levels.matrix, off, and_false, ite_false,
    Select.raw, Derived.tags, agree.rows, agree.off _ _ off]

theorem recorded (s : Plain.Reserve P N M Q H) (valid : Wide.Valid K x)
    (agree : Apart hh c x s.1.1.1) (e : P.SK ↪ Bits N) (enc : P.DK → Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (i : Wide.Slot Q) (bit : Bool) (A : Player P N M)
    (lim : Game.QueryBound A (Q+1)) (room : Nat.clog 2 (Q+2) < H) :
    Tally.view hh c enc fill k pad i bit A s =
      (Levels.firstTree (Copies.pick c) hh (Select.derived enc) fill k (fun _ ↦ A) pad x).eval
        (ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend s.1.1.2 pad)) := by
  simp only [Tally.view, Online.record, rebuilt, agree.table, agree.book_eq, agree.rendered valid]
  rw [mapped_grid_eq (Copies.pick c) hh e fill (Select.derived enc) k A pad lim room valid _
    (blend_eq agree _ _ _)]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
