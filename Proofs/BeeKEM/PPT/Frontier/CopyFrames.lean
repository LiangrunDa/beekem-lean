module

public import Proofs.BeeKEM.PPT.Frontier.CopyProfile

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

def frames (x : Draw P M Q H) (j : Wide.Slot Q) (l : Fin H) : Version P :=
  ⟨(parentAt (Wide.root x j) (Wide.cells (Wide.table x) x j) l).1,
    Wide.table x (Wide.focus j l),List.ofFn fun a : Wide.Index M Q H ↦
      (allKeys (Wide.table x) a, Levels.localBox (Wide.table x) x j l a)⟩

theorem rebuilt (c : Coord M Q) (x : Draw P M Q H) :
    Levels.rebuild (pick c) (index c) x (Training.pool x) (frames x (index c)) = Wide.table x := by
  funext a
  have eq (b : Wide.Address M Q H) :
      Training.pool x (Wide.code M Q H b) = Wide.table x b := by
    rw [Training.pool,Equiv.symm_apply_apply]
  rcases a with u | ⟨s,l⟩ | ⟨s,l⟩
  · simp only [Levels.rebuild,Levels.fromSlot,Wide.use]
    split <;> simp [eq]
  · simp only [Levels.rebuild,Levels.fromSlot,Wide.use]
    split <;> simp [eq]
  · simp only [Levels.rebuild,Levels.fromSlot,Wide.use]
    split
    · split
      · exact eq _
      split
      · subst s
        rfl
      rfl
    rfl

variable (diff : Apart hh c x y) (v : Wide.Valid K x) (fill : P.SK)
    (j : Wide.Slot Q) (l : Fin H) (ps : List P.PK)

include diff

theorem Apart.rest_eq (off : ¬ l.val < (pick c).keep j) :
    Levels.project (pick c) hh j (Wide.table x) y l ps
      (Levels.rest (pick c) fill (index c).val (Wide.table x) y j l) =
    Levels.project (pick c) hh j (Wide.table x) x l ps
      (Levels.rest (pick c) fill 0 (Wide.table x) x j l) := by
  have cut : (if j.val < (index c).val then min H ((pick c).keep j) else 0) = 0 := by
    cases c with
    | inl => simp [pick]
    | inr i =>
      by_cases eq : i = j
      · subst i; simp [index]
      simp [pick,eq]
  simp only [Levels.rest,cut,Nat.not_lt_zero,ite_false,Levels.project_emit,Levels.payload,
    off,false_and,Wide.ciphertext,diff.next]
  simp only [Wide.cells,diff.off j l off,diff.rows]

include v

theorem Apart.front (on : l.val < (pick c).keep j) :
    Levels.project (pick c) hh j (Wide.table x) y l ps (frames y j l) =
    Levels.project (pick c) hh j (Wide.table x) x l ps
      (Levels.rest (pick c) fill 0 (Wide.table x) x j l) := by
  simp only [Levels.rest,Nat.not_lt_zero,ite_false,Levels.project_emit]
  simp only [Levels.project,frames,diff.table,diff.next,Wide.cells,Version.mk.injEq,true_and]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  let r := Levels.route (pick c) hh j (Wide.table x) l p
  have ne : (Wide.code M Q H).symm r ≠ location hh c := by
    have old := (Levels.routed (pick c) hh j (Wide.table x) l p).1
    obtain ⟨a,b⟩ := active on
    have same : location hh c = Wide.focus j l := by
      rw [a,location]
      exact congrArg (Wide.focus j) (Fin.ext b.symm)
    rw [same]
    exact (Wide.Correct.focus_ne old l).symm
  have equal := diff.local_eq j l r ne
  have actual := Levels.localBox_eq fill l v j r
  simp only [Levels.projectBox,Levels.payload,on,true_and,
    List.getElem?_ofFn,Fin.isLt,dite_eq_left,Option.map_some]
  change (if (pick c).mark ((Wide.code M Q H).symm r) = false then
      some (p,Levels.localBox (Wide.table x) y j l r)
    else some (p,Levels.localBox (Wide.table x) y j l r)) = _
  rw [ite_self,equal]
  split
  · rfl
  exact congrArg (fun ct ↦ some (p,ct)) actual

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
