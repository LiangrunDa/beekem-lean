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

abbrev seats (M Q : Nat) := (M+1)+(Q+1)

def mix (d : Nat) (u v : Bank P M Q) : Bank P M Q :=
  fun c ↦ if (finSumFinEquiv c).val < d then v c else u c

theorem mix_zero (u v : Bank P M Q) : mix 0 u v = u := by
  funext c
  simp [mix]

theorem mix_full (u v : Bank P M Q) : mix (seats M Q) u v = v := by
  funext c
  exact ite_eq_left (finSumFinEquiv c).isLt

def tableFor (hh : 0 < H) (d : Nat) (s t : Plain.Reserve P N M Q H) :=
  mix d (bank hh s.1.1.1) (bank hh t.1.1.1)

def offset (Q : Nat) (b : Bool) : Wide.Slot Q := if b then 0 else ⟨Q,Nat.lt_succ_self _⟩

theorem offset_cut (Q : Nat) (b : Bool) :
    FlexEnd.At.cut (offset Q b) b = if b then 0 else Q+1 := by
  cases b <;> rfl

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
