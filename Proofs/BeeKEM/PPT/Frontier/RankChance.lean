module

public import Proofs.BeeKEM.PPT.Frontier.RankBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

abbrev Labels (M : Nat) := User M → Fin (2 ^ span M)

def packed (v : Labels M) : Bits (size M) :=
  fun i ↦ (rank _).symm (v (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem split_packed (v : Labels M) : split M (packed v) = v := by
  funext i
  simp only [split,packed,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem packed_split (v : Bits (size M)) : packed (split M v) = v := by
  funext i
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [packed,split,Equiv.symm_apply_apply]

def unpack (M Q : Nat) : Bits (width M Q) ≃ (Labels M × Labels Q) where
  toFun v := (users M Q v, rows M Q v)
  invFun t := Fin.addCases (packed t.1) (packed t.2)
  left_inv v := by
    funext i
    simp only [users, rows, packed_split]
    refine Fin.addCases (m := size M) (n := size Q) (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.addCases_left]
    rw [Fin.addCases_right]
  right_inv t := by
    simp only [users,rows,Fin.addCases_left,Fin.addCases_right,split_packed]

def labels (M Q : Nat) : Fin (2 ^ width M Q) ≃ (Labels M × Labels Q) :=
  (rank _).symm.trans (unpack M Q)

def clears (X Y : Finset (User M)) (v : Labels M) : Prop :=
  ∃ a, X ⊆ part v a ∧ Disjoint (part v a) Y

open Classical in
noncomputable def probe (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (x : Transcript (User M)) (d : Nat) (j : Fin (2 ^ width M Q)) : Bool :=
  decide (Fits hh k i x d ∧
    clears (Cuts.initial hh i x) (LeafChoice.blocked k x) (labels M Q j).1 ∧
    clears (Cuts.old hh i x) (Cuts.held k i x) (labels M Q j).2)

theorem probe_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (x : Transcript (User M)) (d : Nat) (j : Fin (2 ^ width M Q)) :
    probe hh k i x d j = true ↔ Fits hh k i x d ∧
      clears (Cuts.initial hh i x) (LeafChoice.blocked k x) (labels M Q j).1 ∧
      clears (Cuts.old hh i x) (Cuts.held k i x) (labels M Q j).2 := by
  simp only [probe,decide_eq_true_eq]

theorem probe_covers {hh : 0 < h} {i : Wide.Slot Q} {x : Transcript (User M)}
    (d : Nat) (j : Fin (2 ^ width M Q)) (run : Replay.RealLog Q hh k x)
    (hit : Screen.Accept k i.val x) :
    probe hh k i x d j = true ↔ Cuts.price hh k i x ≤ d ∧
      ∃ a b, Covers (mask i ((rank _).symm j) a b) hh k i x := by
  rw [probe_iff]
  simp only [mask,Cuts.covered_iff run hit]
  constructor
  · rintro ⟨⟨ok,le⟩,⟨a,sub,free⟩,⟨b,old,other⟩⟩
    exact ⟨le,a,b,ok,sub,free,old,other⟩
  rintro ⟨le,a,b,ok,sub,free,old,other⟩
  exact ⟨⟨ok,le⟩,⟨a,sub,free⟩,⟨b,old,other⟩⟩

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
