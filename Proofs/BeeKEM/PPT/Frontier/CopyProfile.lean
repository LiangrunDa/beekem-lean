module

public import Proofs.BeeKEM.PPT.Frontier.CopyBase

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

def location (hh : 0 < H) : Coord M Q → Wide.Address M Q H
  | .inl x => Wide.init x
  | .inr j => Wide.focus j ⟨0,hh⟩

def index : Coord M Q → Wide.Slot Q
  | .inl _ => 0
  | .inr j => j

def pick (c : Coord M Q) : Profile M Q :=
  ⟨fun x ↦ decide (c = Sum.inl x),fun i ↦ if c = Sum.inr i then 1 else 0⟩

structure Apart (hh : 0 < H) (c : Coord M Q) (x y : Draw P M Q H) : Prop where
  rows : y.2 = x.2
  table : Wide.table y = Wide.table x
  other : ∀ a, a ≠ location hh c → y.1 a = x.1 a

theorem marked (hh : 0 < H) (c : Coord M Q) :
    (pick c).leaves.mark (location hh c) = true := by
  cases c <;> simp [pick,location,Wide.init,Wide.focus,Profile.leaves,Mask.mark]

theorem active {i : Wide.Slot Q} {l : Fin H} (lt : l.val < (pick c).keep i) :
    c = .inr i ∧ l.val = 0 := by
  by_cases eq : c = .inr i
  · simp only [pick,eq,ite_true] at lt
    exact ⟨eq,Nat.lt_one_iff.mp lt⟩
  simp [pick,eq] at lt

variable (diff : Apart hh c x y)

include diff

theorem Apart.book_eq :
    Select.book (pick c).leaves y = Select.book (pick c).leaves x := by
  unfold Select.book
  congr 1
  funext a
  by_cases eq : a = location hh c
  · simp only [eq,marked,ite_true]
  rw [diff.other _ eq]

theorem Apart.next (i : Wide.Slot Q) (l : Fin H) :
    parentAt (Wide.root y i) (Wide.cells (Wide.table x) y i) l =
      parentAt (Wide.root x i) (Wide.cells (Wide.table x) x i) l := by
  unfold parentAt
  split
  · rename_i lt
    have ne : Wide.focus (m := M) i ⟨l.val+1,lt⟩ ≠ location hh c := by
      cases c <;> simp [location,Wide.init,Wide.focus,Fin.ext_iff]
    simp only [Wide.cells,diff.other _ ne]
  rw [Wide.root,Wide.root,diff.rows]

theorem Apart.off (i : Wide.Slot Q) (l : Fin H) (no : ¬ l.val < (pick c).keep i) :
    y.1 (Wide.focus i l) = x.1 (Wide.focus i l) := by
  refine diff.other _ fun eq ↦ no ?_
  cases c with
  | inl => contradiction
  | inr j =>
    simp only [location,Wide.focus,Sum.inr.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp [pick]

theorem Apart.local_eq (i : Wide.Slot Q) (l : Fin H) (r : Wide.Index M Q H)
    (ne : (Wide.code M Q H).symm r ≠ location hh c) :
    Levels.localBox (Wide.table x) y i l r = Levels.localBox (Wide.table x) x i l r := by
  simp only [Levels.localBox,diff.next,diff.other _ ne,diff.rows]

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
